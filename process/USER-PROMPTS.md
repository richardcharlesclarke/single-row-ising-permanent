# Research prompts from Dr Richard Clarke

The first eight messages are those Dr Richard Clarke sent in the Ising research chat, in order, from the choice of problem to the release of the preprint. The wording preserves the dictation transcript, including “icing magnet”. The opening question records the research motivation. The reduction in the paper uses an explicit Ising construction and the classical permanent completeness theorem.

## Choosing a research question

Okay, great. Yes, this does work. Right, so what I wanted to do was be, whilst Claude is reviewing the paper that I'm somewhat excitingly about to publish, what I think we can do is given everything that we've talked about in this chat, you'll see that in the document. Listen, we've done it once, we can do it again. Let us use the same approach by which I mean look at the, be keenly aware of the new approaches that have recently been made clear and available in both the lean proof of the Riemann hypothesis a few days ago and VP equals, sorry, doesn't equal VNP proof. There's a couple of different things. In each of those, notably chaining theta lifts together to get a more accurate or minimize the error in the Riemann paper and the geometric approach in the VP equals, excuse me, VP does not equal VNP paper. I want you to look at what we'd suggested about appropriate problems to use these new approaches to attack. We're looking for low-hanging fruit by which I mean problems that are very much like. They might use these novel techniques in order to be solved or that these novel techniques directly illuminate a new path. First thing we need to do is once we develop ideas about what correct problems to solve will be before, once you make some suggestions, then go ahead and see if those problems are still available to capture, by which I mean there's no proof out there. We've already seen that your first suggestion was a proof, I should say a paper published yesterday with exactly that intention, a positive result. So, you know, we missed out by 14 hours or so. So it's entirely plausible that that will happen again. So the usual rules apply. I'm interested in relatively low human effort, high significance, of course. I'm interested in domains of neuroscience, physics and mathematics, I guess, mild bias towards physics. I'm interested in ideally concepts that I can relatively easily access myself. I'm originally a physicist, first degree and I have a PhD in neuroscience. But you know, I'm not telling you that in order that you have a clear idea of what I'm likely to understand. It's been a while. So I'd like stuff that's accessible. Yeah, so like run around for good potential candidates that we might plausibly use these new techniques on to attack. You've seen how we've done it in the previous paper about quitrics. Let's see if we can repeat the trick

## Selecting the Ising magnet

Okay, the icing magnet sounds good. Let's go. We need to make sure that it meets the criteria. Let's check for sure. Well, you say that you've checked. It is not, has not been published previously, that this is novel research. I see that. Yep, you've checked Zenodo. Let's do icing

## Commissioning an independent check

Right, let's do what we did with the qutrit paper. Can you put together a handoff for Claude to check the Ising proof independently, rerun the calculation and see if anyone's already proved it?

## Choosing the reviewer

yes - can you choose sonnet to review on medium effort

## Following the first review

Right, can you keep an eye on Claude and let me know when it’s finished? I’d like to know whether the Ising proof holds up, whether Claude gets the same result from the lattice, and whether anyone’s beaten us to it.

## Testing the general construction

Right, let’s close those gaps. Can you check the normalisation for arbitrary size, run the general construction on a two-by-two matrix without the shortcut, and read the closest papers to see whether their results already imply ours?

## Revising the paper and commissioning a second review

Right, let’s put those checks and the narrower novelty claim into the Ising paper, then give it back to Claude Sonnet on medium effort. Can you keep an eye on it and let me know whether Claude agrees we’ve closed the gaps?

## Authorising publication

Okay, cool, let's, let's go ahead and publish it then. Same as before. Same process, same decisions that we've made. Make sure that it's, I'm not an author but a correspondent. I'm happy to, in fact, keen to publish the prompts. I think this is a new thread, so I think all of the prompts in here are relevant to this paper. Let's do it. Let me know when it's online

## Testing the ferromagnetic counting construction after version one

Right, let’s close that last computational gap. Can you build the two-by-two example for the ferromagnetic counting proof and run it end to end to see whether we recover the permanent?

## Incorporating the calculation in the paper

Hey, okay, so that's very useful and we will definitely need to make an update that, that includes that new, I hesitate to call it a result, but that new gap closing. Okay good. And we'll need to both, as you know, include a paragraph where we said that I think there's a section of the paper that says that this is pending. We need to remove that, edit it appropriately and include the data here. Secondly, I have a question. I'm just going to paste in one sec. Stand by

## Checking the wording of the manuscript

**Editorial question for the Ising paper**

Does any passage in *A boundary-to-interior transition for the Ising partition polynomial* risk making a reader mistake the computational result for a physical claim about the magnet?

The row placement is literal. The paper compares two open square lattices with independently adjustable bonds and the same uniform field applied along one row. With the field on the boundary, the partition polynomial can be computed efficiently. With the field one row inward, it can encode the permanent for the field values specified in the theorem. The word *transition* describes that change in exact computational complexity. A reader coming from statistical mechanics might initially take it to mean a thermodynamic phase transition.

This concern came from a later voice discussion. The phrase “pushing the fence” originated there too. Neither came from the earlier paper reviews. What I’d like to know is whether the manuscript itself gives a reader any reason to make that mistake. If so, which sentence creates the ambiguity, and what is the smallest edit that would clear it up? If the text is already clear, I’m happy to leave it as written.
