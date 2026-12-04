import Frontier.IsingExtractorSchedule
import Frontier.IsingRectangleWidth

namespace Frontier.Ising.Extractor
open Complex Frontier.Ising.Release Frontier.Ising.Rectangle
noncomputable section

private def rootOf (n : ℕ) := Complex.exp (2*Real.pi*I/(2*((2^n.size : ℕ):ℂ)))
private def Ready (n : ℕ) (v : ℕ → ℂ) (s : Frame) :=
  s.digits=n.size ∧ s.root=rootOf n ∧ s.height=initHeight n n.size ∧
  s.xs=(List.range (n*n)).map v
private def AtLine (n : ℕ) (v : ℕ → ℂ) (i : ℕ) (s : Frame) :=
  Ready n v s ∧ s.idx=i ∧ s.entries=selectRange n i
private def q (n i k : ℕ) := n*n+i*n.size+k
private def phase (n k : ℕ) := rootOf n ^ (2^k : ℕ)
private def AtDigit (n : ℕ) (v : ℕ → ℂ) (i k : ℕ) (s : Frame) :=
  AtLine n v i s ∧ s.aux=q n i k ∧ s.eta=phase n k
private def entryLog (n i k p : ℕ) :=
  occupation (1+2*p) 1 (phase n k) ++
  (occupation (1+2*q n i k) 1 (phase n k) ++ pair p (q n i k) 1 (phase n k ^ (-1:ℤ)))
private def digitLog (n i k : ℕ) :=
  occupation (1+2*q n i k) 1 (phase n k ^ (-2:ℤ)) ++
  (selectRange n i).flatMap (entryLog n i k)
private def lineLog (n i : ℕ) := (List.range n.size).flatMap (digitLog n i)
private def varLog (p : ℂ × ℕ) := entryWord (1+2*p.2) p.1

theorem callWiresDistinct {n i p : ℕ} (hi : i<2*n) (hp : p ∈ selectRange n i) (k : ℕ) :
    p < n*n+i*n.size+k := by
  change p ∈ selected n i at hp
  have b : p<n*n := by
    by_cases h : i<n
    · rw [rowSelected (⟨i,h⟩ : Fin n)] at hp
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hp
      exact (Frontier.Ising.Assembly.rowMajor _ _).2.2
    · have bound : i-n<n := by omega
      have eq : i=n+(⟨i-n,bound⟩ : Fin n).val := by simp; omega
      rw [eq,colSelected] at hp
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hp
      exact (Frontier.Ising.Assembly.rowMajor _ _).2.2
  omega

private theorem entryIter (n : ℕ) (v : ℕ → ℂ) (i k : ℕ) (hi : i<2*n) (s : Frame) (h : AtDigit n v i k s) :
    ∃ t, forAction n .entries (execute n v oneEntry) s =
      ⟨.next,t,(selectRange n i).flatMap (entryLog n i k)⟩ ∧ AtDigit n v i k t := by
  unfold forAction
  rw [h.1.2.2]
  apply loopRule (P:=AtDigit n v i k) _ s h
  intro p hp a ha
  have order : p<q n i k := callWiresDistinct hi hp k
  refine ⟨{a with bit:=p},?_,ha⟩
  simp only [oneEntry,steps,List.foldr,execute,seq,thenRun,action,nop,entryLog,
    invoke,ha.2.1,ha.2.2,occupationAgrees,pairAgrees order,List.append_nil]

private theorem digitIter (n : ℕ) (v : ℕ → ℂ) (i : ℕ) (hi : i<2*n) (s : Frame) (h : AtLine n v i s) :
    ∃ t, forAction n .digits (execute n v oneDigit) s =
      ⟨.next,t,lineLog n i⟩ ∧ AtLine n v i t := by
  unfold forAction lineLog
  rw [h.1.1]
  apply loopRule (P:=AtLine n v i) _ s h
  intro k _ a ha
  let b := {a with k:=k,aux:=n*n+a.idx*a.digits+k,eta:=a.root^(2^k:ℕ)}
  have hb : AtDigit n v i k b := ⟨ha,by simp [b,q,ha.2.1,ha.1.1],by simp [b,phase,ha.1.2.1]⟩
  obtain ⟨t,ht,ht'⟩ := entryIter n v i k hi b hb
  refine ⟨t,?_,ht'.1⟩
  simp only [oneDigit,steps,List.foldr,execute,action,seq,thenRun,put,invoke,occupationAgrees]
  dsimp only [b] at ht
  rw [ht]
  simp only [nop,List.nil_append,List.append_nil,digitLog]
  simp [q,phase,ha.2.1,ha.1.1,ha.1.2.1]

private theorem lineIter (n : ℕ) (v : ℕ → ℂ) (s : Frame) (h : Ready n v s) :
    ∃ t, forAction n .lines (execute n v oneLine) s =
      ⟨.next,t,(List.range (2*n)).flatMap (lineLog n)⟩ ∧ Ready n v t := by
  unfold forAction
  apply loopRule (P:=Ready n v) _ s h
  intro i hi a ha
  let b := {a with idx:=i,entries:=selectRange n i}
  obtain ⟨t,ht,ht'⟩ := digitIter n v i (List.mem_range.mp hi) b ⟨ha,rfl,rfl⟩
  refine ⟨t,?_,ht'.1⟩
  simp only [oneLine,steps,List.foldr,execute,action,seq,thenRun,put]
  change thenRun (forAction n .digits (execute n v oneDigit) b) nop = _
  simp [ht,thenRun,nop]

private theorem varIter (n : ℕ) (v : ℕ → ℂ) (s : Frame) (h : Ready n v s) :
    ∃ t, forAction n .variables (execute n v (steps [.entry])) s =
      ⟨.next,t,((List.range (n*n)).map v).zipIdx.flatMap varLog⟩ ∧ Ready n v t := by
  unfold forAction
  rw [h.2.2.2]
  apply loopRule (P:=Ready n v) _ s h
  intro p _ a ha
  exact ⟨{a with bit:=p.2,x:=p.1},by simp [steps,execute,action,seq,emit,nop,thenRun,varLog],ha⟩

-- This projection can be compared directly with the original extractor.
-- The statement interpreter above retains assignments and outcomes.
private def total (n : ℕ) (v : ℕ → ℂ) :=
  initial ++ (ends (initHeight n n.size) ++
   ((((List.range (n*n)).map v).zipIdx.flatMap varLog) ++
   ((List.range (2*n)).flatMap (lineLog n) ++ ends (initHeight n n.size))))

private theorem afterInit (n : ℕ) (v : ℕ → ℂ) (s : Frame) (hs : Ready n v s) :
    ∃ t, execute n v (.forIn .variables (steps [.entry]) (.forIn .lines oneLine tailCode)) s =
      ⟨.returned,t,(((List.range (n*n)).map v).zipIdx.flatMap varLog) ++
         ((List.range (2*n)).flatMap (lineLog n) ++ ends (initHeight n n.size))⟩ ∧ Ready n v t := by
  obtain ⟨a,ha,ha'⟩ := varIter n v s hs
  obtain ⟨b,hb,hb'⟩ := lineIter n v a ha'
  refine ⟨b,?_,hb'⟩
  change thenRun (forAction n .variables (execute n v (steps [.entry])) s)
    (fun u => thenRun (forAction n .lines (execute n v oneLine) u) (execute n v tailCode)) = _
  rw [ha]; dsimp only [thenRun]; rw [hb]
  simp [thenRun,tailCode,steps,execute,action,emit,seq,nop,stop,hb'.2.2.1]


private theorem skipLeft (b : Cmd) : seq nop b = b := rfl

set_option maxHeartbeats 2500000 in
private theorem imperative (n : ℕ) (hn : 0<n) (v : ℕ → ℂ) (s : Frame) :
    ∃ t, execute n v mainCode s = ⟨.returned,t,total n v⟩ ∧ Ready n v t := by
  let a := {s with digits:=n.size,modulus:=2^n.size,root:=rootOf n,height:=initHeight n n.size,xs:=(List.range (n*n)).map v}
  have h : Ready n v a := ⟨rfl,rfl,rfl,rfl⟩
  obtain ⟨t,ht,ht'⟩ := afterInit n v a h
  refine ⟨t,?_,ht'⟩
  have pos : ¬n<1 := by omega
  have prefixRun (rest : Script) :
      execute n v (steps [.digits,.modulus,.root,.init,.symbols,.boundary] rest) s =
      let r := execute n v rest a
      ⟨r.status,r.locals,initial ++ (ends (initHeight n n.size) ++ r.log)⟩ := by
    simp only [steps,List.foldr,execute,seq,action,put,emit,thenRun,List.nil_append]
    rfl
  unfold mainCode
  change seq nop (seq (if n<1 then execute n v (steps [.reject]) else nop) _) s = _
  rw [ite_eq_right pos,skipLeft,skipLeft]
  rw [prefixRun,ht]
  rfl


private theorem totalEq (n : ℕ) (v : ℕ → ℂ) : total n v = program n v := by
  rfl

theorem translatedExecution (n : ℕ) (hn : 0<n) (v : ℕ → ℂ) (s : Frame) :
    ∃ t, execute n v mainCode s = ⟨.returned,t,program n v⟩ ∧
      t.height = programHeight n ∧ t.xs = (List.range (n*n)).map v := by
  obtain ⟨t,ht,h⟩ := imperative n hn v s
  exact ⟨t,by rwa [←totalEq],h.2.2.1,h.2.2.2⟩


-- Source-level outcome and the physical rectangle are tied together here.
theorem checkedRelease :
    (∃ pre : List String, compilerLines = pre ++ [header] ++ render 1 mainCode ++ [""]) ∧
    (∀ (n : ℕ) (_ : 0<n) (v : ℕ → ℂ) (s : Frame),
      ∃ t, execute n v mainCode s = ⟨.returned,t,program n v⟩ ∧
        t.height=programHeight n ∧ t.xs=(List.range (n*n)).map v) :=
  ⟨exactSource,translatedExecution⟩

theorem rejectsZero (v : ℕ → ℂ) (s : Frame) :
    execute 0 v mainCode s = ⟨.raised,s,[]⟩ := rfl

def insertEarly : Script → Script
  | .empty => .empty
  | .cons op rest => .cons op (if op = .symbols then .cons .finish rest else insertEarly rest)
  | .guard body rest => .guard (insertEarly body) (insertEarly rest)
  | .forIn l body rest => .forIn l (insertEarly body) (insertEarly rest)

theorem earlyWidth (v : ℕ → ℂ) (s : Frame) :
    (execute 1 v (insertEarly mainCode) s).log.length = 8 := by rfl

theorem releasedWidthOne (v : ℕ → ℂ) (s : Frame) :
    (execute 1 v mainCode s).log.length = 1444 := by
  obtain ⟨t,h,_,_⟩ := translatedExecution 1 (by decide) v s
  rw [h]; change (program 1 v).length = _
  calc
    _ = _ := congrArg List.length (sourceColumns (n:=1) (by decide) v)
    _ = _ := emittedWidth (n:=1) (by decide) (fun i j => v (Frontier.Ising.Assembly.address i j))
    _ = 1444 := by decide

theorem earlyDiffers (v : ℕ → ℂ) (s : Frame) :
    (execute 1 v (insertEarly mainCode) s).log ≠ (execute 1 v mainCode s).log := by
  intro eq
  have len := congrArg List.length eq
  rw [earlyWidth,releasedWidthOne] at len
  contradiction

#print axioms checkedRelease
#print axioms earlyDiffers

end
end Frontier.Ising.Extractor
