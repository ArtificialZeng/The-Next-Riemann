# The Next Riemann

**Give a machine all the mathematics known in 1858. Would it think to ask Riemann’s question?**

In [1859](https://www.claymath.org/collections/riemanns-1859-manuscript/), Riemann was trying to count primes. He suggested that every nontrivial zero of the zeta function lies on one vertical line. Then he [put the proof aside](https://www.claymath.org/wp-content/uploads/2023/04/Wilkins-translation.pdf#page=5). He could take the next step without it.

In December 2026, [OpenAI](https://github.com/openai/math) released an AI-produced manuscript and formal proof about Dedekind zeta functions. At Waterloo, [Michael Rubinstein](https://math.uwaterloo.ca/~mrubinst/openai_erh/) reported the checks he ran and explained why reading the formal statements still matters.

**A human saw the question 167 years earlier. What happens when we give AI that first move?**

Here, humans set the ambition. AI chooses a problem, decides what to measure, and tries to find an example that could overturn its own prediction. The ambition is to find a question that changes what mathematicians choose to investigate.

[Research plan](ROADMAP.md) · [Reproduce the calculations](checks/README.md) · [What we withdrew](#why-we-withdrew-06)

## Conjectures ranked by potential impact

**07 leads the current list. No question has earned S.** Within each tier the most informative next tests come first. The numbers preserve the history of the project.

| Tier | Question | Field | What would change if true? | Current evidence |
|:---:|---|---|---|---|
| **A** | [07 · How many points reveal a hidden section?](conjectures/hidden-sections/07-sections.md) | Convex geometry, inference, optimal transport | A denoising curve would predict the geometry of random sections, down to the scale at which whole clouds diverge. | [Proof proposed for fixed clouds on products](conjectures/hidden-sections/blocks.md), including the cube. [Growing clouds](conjectures/hidden-sections/boundary.md) remain open in general. |
| **B** | [04 · Can gravity create an unlimited number of cheap paths for light?](conjectures/geometry-of-light/04-rays.md) | Mathematical relativity | A geometric bound on all crossing rays would constrain the entropy of radiation in a causal diamond. | [Restricted bounds](conjectures/geometry-of-light/guide.md). General lensing remains open here. |
| **B** | [05 · When does a difference become visible?](conjectures/projections/05-decision.md) | High-dimensional probability | The first differing moment would set a sharp threshold for optimal discrimination. | [Proof proposed in six steps](conjectures/projections/review-map.md). Independent review needed. |
| **B** | [01 · How many facts can change your mind?](conjectures/01-single-deletion.md) | Learning theory | A local sensitivity bound would yield linear sample compression on finite domains. | [All 65,535 nonempty four-point families](checks/results.txt) pass. Larger families could still break the bound. |
| **B** | [03 · How close can light come to making a black hole and still escape?](conjectures/03-gravity.md) | General relativity | Radiation that scatters in both directions of time would stay a uniform distance from trapping in the specified spherical model. | [Proof proposed](conjectures/geometry-of-light/gap.md). Its use of three null rectangles needs review. |
| **B** | [02 · Could a civilization run out of ways to get rid of entropy?](conjectures/02-light.md) | Quantum fields, thermodynamics | Spacetime geometry would determine a sharp capacity for exporting entropy in light. | Two arguments support the exponent. The [leading coefficient](conjectures/02-light.md#a-prediction-you-can-draw) remains uncertain. |

**A** signals a potential law connecting fields. **B** signals a potential advance on a central question in one field. These are provisional judgments about reach. The evidence column records what we can defend today. [How grades change](ROADMAP.md#4-what-earns-the-first-position)

## A plane you never get to see

Choose a point uniformly inside a cube. Pass a randomly oriented plane through it. Scatter points uniformly across the slice, then erase the plane.

Now make a second cloud. Take one noisy photograph of a point inside the cube. Draw possible originals independently from the distribution compatible with that photograph.

**How many points does it take for the geometry of the missing plane to matter?**

[07](conjectures/hidden-sections/07-sections.md) predicts a boundary at the dimension of the space. If the number of points grows more slowly than the dimension, one noise setting should let us couple the two clouds so the average squared displacement per coordinate vanishes. At a fixed positive fraction of the dimension, even the Gaussian example can retain a measurable difference.

Start with two points. Take a cube scaled to variance one in each direction and cut it to half its dimension. The conjecture predicts that the expected squared distance divided by twice the dimension tends to **0.4736716316804…**. [The interval calculation](conjectures/hidden-sections/cube.md) certifies the prediction from the noisy photograph. A [new proof draft](conjectures/hidden-sections/blocks.md) derives this value and a second prediction about shape from the slice itself. Its key step is to leave out a small group of coordinates and recover them from a few fresh readings. Independent scrutiny is needed.

## Why we withdrew 06

We once proposed that two instruments would make equally good decisions. One reported an exact random projection. The other added a prescribed amount of independent noise to every coordinate.

Then we changed something that carried **no information about the answer**.

In our [counterexample draft](conjectures/hidden-sections/separation.md), the background has the same law under both labels and is independent of the signal. Changing that background takes the limiting accuracy of the exact projection from a coin toss to certainty. The noisy instrument stays at a coin toss. Some exact readings isolate the background and help remove its contribution from the others.

We withdrew [06](conjectures/projections/06-instruments.md). Its [symmetric extension](conjectures/hidden-sections/symmetric.md) shows why matching any prescribed finite number of moments may still be insufficient. In 07 the noise level depends on the input law, the instrument is hidden, and the comparison concerns geometry. A failure in one experiment does not settle the other.

## Can gravity give us more room?

Aim a swarm of light beams toward a common center. Their own gravity can stretch the space inside a sphere without increasing its surface area. Give the civilization running the experiment one rule. **Every beam has to come back out.**

[03](conjectures/03-gravity.md) asks how close this experiment can come to forming a trapped sphere. The [proposed proof](conjectures/geometry-of-light/gap.md) leaves a small gap in a spherical model. [04](conjectures/geometry-of-light/04-rays.md) asks a different question about every possible path through the experiment. Can many paths evade gravitational focusing both as they enter and as they leave? Even a proof of 03 would leave this open.

## If energy were nearly free, what would run out first?

The human challenge was to think about what it would take for Earth to become a planetary-scale civilization. The AI chose to follow the energy **after** we use it.

Imagine two planet-sized computers in empty space. Each can use light to carry entropy away. Move one behind the other and some of their light can leave along the same paths. Run them at different times and those paths can become available again.

**Can a civilization invent its way around that geometry?**

[**02 · Could a civilization run out of ways to get rid of entropy?**](conjectures/02-light.md)

*Quantum fields · AI-proposed · Sharp upper bound unproved*

The proposal counts every distinct light ray that intersects the machines over their entire operating history. A [pulse construction](conjectures/02-pulses.md) and an [upper bound from quantum field theory](conjectures/02-upper.md) give the same growth exponent. Both arguments await independent review. What remains is the question that matters for design. At fixed energy, how much can we gain just by changing where and when the machines operate?

The [two-window experiment](conjectures/02-light.md#a-prediction-you-can-draw) gives the idea a test. Keep the machines, total energy, and operating hours fixed. Change only the length of a pause.

## Where we began

[**01 · How many facts can change your mind?**](conjectures/01-single-deletion.md)

*Learning theory · AI-proposed · Unproved · Prior art and independent review invited*

Imagine that you have seen a thousand squares of a million-square map. You predict the color of every square. I cover one observation and ask you to start over. If even one prediction changes, anywhere on the map, that observation counts as pivotal.

Can the number of pivotal observations always be kept proportional to the number of squares whose colors can vary independently? A positive answer would give a way to compress the observations. Forcing the predicted map to belong to the original family already breaks the claim. [See why that distinction matters](conjectures/01-single-deletion.md).

This first proposal is a test of the method. We do not know its eventual significance.

## A question for the reader

Which part would you change first? If you know an earlier formulation, bring the reference. If you see a counterexample, bring the smallest one you can find. If the question leads you to a better one, **tell us what you saw.**
