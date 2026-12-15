module

public meta import Lean.Elab.Command
public meta import Lean.DocString
-- One `import all` line per module of the libraries, so that proofs are visible to the dependency
-- traversal (the module system hides them from a plain `import`): every module of `Camus/`
-- (`Basic/`, `External/` and the paper's library) and the paper's Solution in `palomar/`, but not
-- the Challenge, which holds a copy of the definitions of `Camus/Defs.lean`; then every module of
-- the libraries that this repository requires, `Phylogenetics`, `PhyloNetwork` and `Allman2011`
-- (lean4-phylogenetics, docs/CONVENTIONS.md, Section 3). Generate the lines, in the C locale, with
--   { find Camus -name '*.lean'; cd palomar && find . -name Solution.lean; } |
--     sed 's#^\./##; s/\.lean$//; s#/#.#g; s/^/import all /' | sort
--   for p in Phylogenetics PhyloNetwork Allman2011; do
--     (cd .lake/packages/$p && find $p -name '*.lean') |
--       sed 's/\.lean$//; s#/#.#g; s/^/import all /' | sort; done
import all Camus.Basic.Algebra.BigOperators.Fintype
import all Camus.Basic.Combinatorics.SimpleGraph.Acyclic
import all Camus.Basic.Combinatorics.SimpleGraph.Cycles
import all Camus.Basic.Combinatorics.SimpleGraph.Paths
import all Camus.Basic.Data.Fin.Basic
import all Camus.Basic.Data.Finset.Basic
import all Camus.Basic.Data.List.Basic
import all Camus.Basic.Data.List.Foldl
import all Camus.Basic.Data.List.Lattice
import all Camus.Basic.Logic.Relation
import all Camus.Basic.MeasureTheory.Measure.Tendsto
import all Camus.Complexity.Backtracking
import all Camus.Complexity.BudgetBacktracking
import all Camus.Complexity.BudgetProgram
import all Camus.Complexity.Counts
import all Camus.Complexity.Delta
import all Camus.Complexity.Memory
import all Camus.Complexity.PeakMemory
import all Camus.Complexity.PeakMemoryBudget
import all Camus.Complexity.Program
import all Camus.Complexity.Space
import all Camus.Complexity.Tables
import all Camus.Complexity.Timed
import all Camus.DP.Computable
import all Camus.DP.Correctness
import all Camus.DP.Definition1
import all Camus.DP.Frontier
import all Camus.DP.Packing
import all Camus.DP.Theorem1
import all Camus.Defs
import all Camus.External.AllmanDegnanRhodes2011.FourTaxa
import all Camus.External.NMSC.AnomalyGeneral
import all Camus.External.NMSC.AnomalyRegion
import all Camus.External.NMSC.AnomalyShapes
import all Camus.External.NMSC.Displayed
import all Camus.External.NMSC.FourComponents
import all Camus.External.NMSC.GeneLaw
import all Camus.External.NMSC.Pairs
import all Camus.External.NMSC.Pattern
import all Camus.External.NMSC.Splits
import all Camus.External.NMSC.Swap
import all Camus.External.NMSC.ThreeCycle
import all Camus.External.WarnowTabatabaeeEvans.Observation2
import all Camus.External.WarnowTabatabaeeEvans.Sampling
import all Camus.External.WarnowTabatabaeeEvans.SiteModel
import all Camus.Galled.Basic
import all Camus.Galled.Bounds
import all Camus.Galled.Counterexamples
import all Camus.Galled.TreeIsomorphism
import all Camus.Galled.Triangles
import all Camus.Network.Baseline.Clades
import all Camus.Network.Baseline.Cuts
import all Camus.Network.Baseline.Main
import all Camus.Network.Clades
import all Camus.Network.Code
import all Camus.Network.Completeness.AddEdge
import all Camus.Network.Completeness.Admissible
import all Camus.Network.Completeness.Anchors
import all Camus.Network.Completeness.Baseline
import all Camus.Network.Completeness.CanonicalWires
import all Camus.Network.Completeness.Cycles
import all Camus.Network.Completeness.Decode
import all Camus.Network.Completeness.Degrees
import all Camus.Network.Completeness.Encoding
import all Camus.Network.Completeness.Footprints
import all Camus.Network.Completeness.Iso
import all Camus.Network.Completeness.Main
import all Camus.Network.Completeness.Order
import all Camus.Network.Completeness.Reachability
import all Camus.Network.Completeness.Reduction
import all Camus.Network.Completeness.Splitting
import all Camus.Network.Completeness.Transport
import all Camus.Network.Completeness.Tree
import all Camus.Network.Completeness.Wires
import all Camus.Network.Cuts
import all Camus.Network.Isomorphism.Invariance
import all Camus.Network.Isomorphism.Rename
import all Camus.Network.Quartets
import all Camus.Network.Realization.Basic
import all Camus.Network.Realization.Binary
import all Camus.Network.Realization.Cactus
import all Camus.Network.Realization.Cones
import all Camus.Network.Realization.Construction
import all Camus.Network.Realization.CycleFootprint
import all Camus.Network.Realization.CycleWires
import all Camus.Network.Realization.Cycles
import all Camus.Network.Realization.DAG
import all Camus.Network.Realization.Degrees
import all Camus.Network.Realization.Refinement
import all Camus.Network.Realization.Subdivision
import all Camus.Network.Realization.Support
import all Camus.Network.Realization.SupportClades
import all Camus.Network.Realization.Wires
import all Camus.Network.Reticulations
import all Camus.Network.RootAbove.Defs
import all Camus.Network.RootAbove.Display
import all Camus.Network.RootAbove.Example
import all Camus.Network.RootAbove.Main
import all Camus.Network.RootAbove.Outgroup
import all Camus.Network.RootAbove.Pairs
import all Camus.Network.RootAbove.RootWire
import all Camus.Network.RootAbove.Splits
import all Camus.Network.RootAbove.Subdivision
import all Camus.Network.RootAbove.Transport
import all Camus.Network.RootedIso
import all Camus.Network.SingleEdge
import all Camus.Network.SingleEdge.Deeper
import all Camus.Network.SingleEdge.Switchings
import all Camus.Network.Subdivision.Colors
import all Camus.Network.Subdivision.Counterexample
import all Camus.Network.Subdivision.Cuts
import all Camus.Network.Subdivision.Incoming
import all Camus.Network.Subdivision.Invariance
import all Camus.Network.Subdivision.Switching
import all Camus.Network.Subdivision.Wires
import all Camus.Network.TreeBased.Branch
import all Camus.Network.TreeBased.Display
import all Camus.Network.TreeBased.Glue
import all Camus.Network.TreeBased.Main
import all Camus.Network.TreeBased.Root
import all Camus.Pipelines.Algorithm1
import all Camus.Pipelines.Astral
import all Camus.Pipelines.AstralTree
import all Camus.Pipelines.Coalescent
import all Camus.Pipelines.Coalescent.Frequencies
import all Camus.Pipelines.Coalescent.Quartets
import all Camus.Pipelines.Coalescent.Sampling
import all Camus.Pipelines.Coalescent.Topology
import all Camus.Pipelines.Counterexample
import all Camus.Pipelines.Filtering
import all Camus.Pipelines.Inclusion
import all Camus.Pipelines.InclusionOutgroup
import all Camus.Pipelines.NMSC.Anomaly
import all Camus.Pipelines.NMSC.AnomalyBoundary
import all Camus.Pipelines.NMSC.AnomalyGeneral
import all Camus.Pipelines.NMSC.AnomalyRegion
import all Camus.Pipelines.NMSC.BaseTree
import all Camus.Pipelines.NMSC.Bridge
import all Camus.Pipelines.NMSC.DisplayedTrees
import all Camus.Pipelines.NMSC.Filtering
import all Camus.Pipelines.NMSC.GraphTrees
import all Camus.Pipelines.NMSC.Pipeline
import all Camus.Pipelines.NMSC.Quartets
import all Camus.Pipelines.NMSC.Recovery
import all Camus.Pipelines.NMSC.Swap
import all Camus.Pipelines.NMSC.Switchings
import all Camus.Pipelines.NMSC.Trees
import all Camus.Pipelines.NMSC.Uniqueness
import all Camus.Pipelines.Pipeline
import all Camus.Pipelines.Recovery
import all Camus.Pipelines.SNP
import all Camus.Pipelines.SNPCondition
import all Camus.Pipelines.Statistical
import all Camus.Pipelines.Theorem6Gap
import all Camus.Pipelines.Uniqueness
import all Camus.Preliminaries.Figure1
import all Camus.Preliminaries.Lemma1.Cuts
import all Camus.Preliminaries.Lemma1.Switches
import all Camus.Preliminaries.Lemma1.Tree
import all Camus.Preliminaries.Lemma1.Unique
import all Camus.Preliminaries.Lemmas
import all Camus.Restriction.Backtracking
import all Camus.Restriction.Construction
import all Camus.Restriction.Correctness
import all Camus.Restriction.Counterexample
import all Camus.Restriction.Defs
import all Camus.Restriction.Forest
import all Camus.Restriction.Main
import all Camus.Restriction.Monotonicity
import all Camus.Restriction.Optimality
import all Camus.Restriction.Saturation
import all Camus.Restriction.StoppingRule
import all Camus.Restriction.Witness
import all Camus.Score
import all Camus.Solution
import all Camus.Tree.Forest
import all Camus.Tree.Geometry
import all Camus.Tree.Lemma2
import all Phylogenetics.Coalescent.Absorption
import all Phylogenetics.Coalescent.BinaryForest
import all Phylogenetics.Coalescent.Defs
import all Phylogenetics.Coalescent.Factorization
import all Phylogenetics.Coalescent.Forest
import all Phylogenetics.Coalescent.Lump
import all Phylogenetics.Coalescent.Outcome
import all Phylogenetics.Coalescent.PMF
import all Phylogenetics.Coalescent.Relabel
import all Phylogenetics.Coalescent.Tavare
import all Phylogenetics.Coalescent.Times.DeathProcess
import all Phylogenetics.Coalescent.Times.Forest
import all Phylogenetics.Coalescent.Times.Kingman
import all Phylogenetics.Coalescent.Times.Measurable
import all Phylogenetics.Coalescent.Times.Population
import all Phylogenetics.Coalescent.Times.Sources
import all Phylogenetics.Coalescent.Times.Topology
import all Phylogenetics.Coalescent.Trace
import all Phylogenetics.Computation.Caterpillar5
import all Phylogenetics.Computation.Codes
import all Phylogenetics.Computation.Engine
import all Phylogenetics.Computation.FiveTaxa
import all Phylogenetics.Computation.FourTaxa
import all Phylogenetics.Computation.ThreeTaxa
import all Phylogenetics.Computation.Toolkit
import all Phylogenetics.ForMathlib.Algebra.BigOperators.List
import all Phylogenetics.ForMathlib.Analysis.AnalyticZeroSet
import all Phylogenetics.ForMathlib.Analysis.MatrixExponential
import all Phylogenetics.ForMathlib.Analysis.SpecialFunctions.GibbsInequality
import all Phylogenetics.ForMathlib.Combinatorics.SimpleGraph.DeleteEdges
import all Phylogenetics.ForMathlib.Data.Fin.Basic
import all Phylogenetics.ForMathlib.Data.Fin.VecNotation
import all Phylogenetics.ForMathlib.Data.Finset.Basic
import all Phylogenetics.ForMathlib.Data.Finset.Card
import all Phylogenetics.ForMathlib.Data.Matrix.Mul
import all Phylogenetics.ForMathlib.Data.Set.Card
import all Phylogenetics.ForMathlib.Logic.Relation
import all Phylogenetics.ForMathlib.MeasureTheory.CountablePiecewise
import all Phylogenetics.ForMathlib.MeasureTheory.HaarPreimage
import all Phylogenetics.ForMathlib.MeasureTheory.WithTop
import all Phylogenetics.ForMathlib.Probability.Distributions.Exponential
import all Phylogenetics.ForMathlib.Probability.Distributions.Gaussian
import all Phylogenetics.ForMathlib.Probability.Independence.Pi
import all Phylogenetics.ForMathlib.Probability.UniformOn
import all Phylogenetics.Graph.Basic
import all Phylogenetics.Graph.Blobs
import all Phylogenetics.Graph.BridgeCutLaminar
import all Phylogenetics.Graph.Connectivity
import all Phylogenetics.Graph.CutUniqueness
import all Phylogenetics.Graph.Defs
import all Phylogenetics.Graph.Degree
import all Phylogenetics.Graph.Tree
import all Phylogenetics.Hierarchy.Basic
import all Phylogenetics.Hierarchy.Counts
import all Phylogenetics.Hierarchy.Defs
import all Phylogenetics.Hierarchy.Quartets
import all Phylogenetics.Hierarchy.RootLocation
import all Phylogenetics.Hierarchy.SpeciesTree
import all Phylogenetics.MSC.Basic
import all Phylogenetics.MSC.Classify
import all Phylogenetics.MSC.Contract
import all Phylogenetics.MSC.Defs
import all Phylogenetics.MSC.History
import all Phylogenetics.MSC.Marginal
import all Phylogenetics.MSC.MultiSample
import all Phylogenetics.MSC.Relabel
import all Phylogenetics.MSC.Shapes
import all Phylogenetics.MSC.Small
import all Phylogenetics.MSC.Times.Basic
import all Phylogenetics.MSC.Times.Defs
import all Phylogenetics.MSC.Times.Marginal
import all Phylogenetics.MSC.Times.Topology
import all Phylogenetics.Models.Distribution
import all Phylogenetics.Models.Pruning
import all Phylogenetics.Models.SiteLaw
import all Phylogenetics.Models.Substitution
import all Phylogenetics.NMSC.Analytic
import all Phylogenetics.NMSC.Basic
import all Phylogenetics.NMSC.ChoiceMetric
import all Phylogenetics.NMSC.Defs
import all Phylogenetics.NMSC.DisplayedTreeModel
import all Phylogenetics.NMSC.Exchangeability
import all Phylogenetics.NMSC.Factor
import all Phylogenetics.NMSC.Generic
import all Phylogenetics.NMSC.Glue
import all Phylogenetics.NMSC.History
import all Phylogenetics.NMSC.Induced
import all Phylogenetics.NMSC.InducedAbove
import all Phylogenetics.NMSC.InducedParams
import all Phylogenetics.NMSC.InducedRestrict
import all Phylogenetics.NMSC.InducedSuppress
import all Phylogenetics.NMSC.Inheritance
import all Phylogenetics.NMSC.Level1.Arms
import all Phylogenetics.NMSC.Level1.Basic
import all Phylogenetics.NMSC.Level1.Consistency
import all Phylogenetics.NMSC.Level1.Context
import all Phylogenetics.NMSC.Level1.Cycle
import all Phylogenetics.NMSC.Level1.Defs
import all Phylogenetics.NMSC.Level1.Displays
import all Phylogenetics.NMSC.Level1.GeneTrees
import all Phylogenetics.NMSC.Level1.General
import all Phylogenetics.NMSC.Level1.MetricCycle.Basic
import all Phylogenetics.NMSC.Level1.MetricCycle.Instance
import all Phylogenetics.NMSC.Level1.MetricCycle.RationalLengths
import all Phylogenetics.NMSC.Level1.MetricCycle.Realization
import all Phylogenetics.NMSC.Level1.MetricCycle.Reflection
import all Phylogenetics.NMSC.Level1.Process
import all Phylogenetics.NMSC.Level1.Sampling
import all Phylogenetics.NMSC.Level1.Symmetry
import all Phylogenetics.NMSC.Marginal
import all Phylogenetics.NMSC.SpeciesTree
import all Phylogenetics.NMSC.Symmetry
import all Phylogenetics.NMSC.TreeCF
import all Phylogenetics.NMSC.Witness
import all Phylogenetics.Network.AncestralRestriction
import all Phylogenetics.Network.Basic
import all Phylogenetics.Network.CutHierarchy
import all Phylogenetics.Network.Cuts
import all Phylogenetics.Network.Defs
import all Phylogenetics.Network.DeletedArcs
import all Phylogenetics.Network.Induced
import all Phylogenetics.Network.InducedMetric
import all Phylogenetics.Network.Level1.CyclicOrder
import all Phylogenetics.Network.Level1.Defs
import all Phylogenetics.Network.Level1.Digraph.Basic
import all Phylogenetics.Network.Level1.Digraph.Complete
import all Phylogenetics.Network.Level1.Digraph.CompleteCycle
import all Phylogenetics.Network.Level1.Digraph.CompleteDesc
import all Phylogenetics.Network.Level1.Digraph.CompleteEmbed
import all Phylogenetics.Network.Level1.Digraph.Correspondence
import all Phylogenetics.Network.Level1.Digraph.CycleHybrid
import all Phylogenetics.Network.Level1.Digraph.Defs
import all Phylogenetics.Network.Level1.Digraph.Invariance
import all Phylogenetics.Network.Level1.Digraph.Invariant
import all Phylogenetics.Network.Level1.Digraph.InvariantCycle
import all Phylogenetics.Network.Level1.Digraph.InvariantSide
import all Phylogenetics.Network.Level1.Digraph.InvariantTree
import all Phylogenetics.Network.Level1.Digraph.OfNet
import all Phylogenetics.Network.Level1.Digraph.Sound
import all Phylogenetics.Network.Level1.LevelOne
import all Phylogenetics.Network.Level1.ToRootedNetwork
import all Phylogenetics.Network.OfHierarchy
import all Phylogenetics.Network.PendantCuts
import all Phylogenetics.Network.Quartets
import all Phylogenetics.Network.Semidirected
import all Phylogenetics.Network.TreeOfBlobs
import all Phylogenetics.Tree.AstralDP
import all Phylogenetics.Tree.Defs
import all Phylogenetics.Tree.Detach
import all Phylogenetics.Tree.FourPoint
import all Phylogenetics.Tree.GeneTree.AnchorNode
import all Phylogenetics.Tree.GeneTree.Annotate
import all Phylogenetics.Tree.GeneTree.Basic
import all Phylogenetics.Tree.GeneTree.Quartets
import all Phylogenetics.Tree.GeneTree.Timed
import all Phylogenetics.Tree.GeneTree.TimedInduce
import all Phylogenetics.Tree.GeneTree.TimedPaths
import all Phylogenetics.Tree.GeneTree.Vertices
import all Phylogenetics.Tree.Metric
import all Phylogenetics.Tree.NNI
import all Phylogenetics.Tree.NeighborJoining
import all Phylogenetics.Tree.RobinsonFoulds
import all Phylogenetics.Tree.Splice
import all Phylogenetics.Tree.Splits
import all Phylogenetics.Tree.SplitsEquivalence
import all Phylogenetics.Tree.Star
import all Phylogenetics.Tree.XTree
import all PhyloNetwork.External.HuberEtAl2025.Theorem51
import all PhyloNetwork.External.MitchellAllmanRhodes2019.CutModel
import all PhyloNetwork.External.MitchellAllmanRhodes2019.T1Limit
import all PhyloNetwork.External.MitchellAllmanRhodes2019.T3Density
import all PhyloNetwork.External.MitchellAllmanRhodes2019.T3Limit
import all PhyloNetwork.External.MitchellAllmanRhodes2019.T3Test
import all PhyloNetwork.External.Rhodes2020.Theorem2
import all PhyloNetwork.External.SolisLemus2016.Network
import all PhyloNetwork.ForMathlib.Analysis.SpecialFunctions.EntropyExcess
import all PhyloNetwork.ForMathlib.Analysis.SpecialFunctions.Erf
import all PhyloNetwork.ForMathlib.Probability.GaussianPlane
import all PhyloNetwork.ForMathlib.Probability.GaussianStrip
import all PhyloNetwork.ForMathlib.Probability.GaussianTail
import all PhyloNetwork.ForMathlib.Probability.Transfer
import all PhyloNetwork.InducedSplits
import all PhyloNetwork.Level1Blobs
import all PhyloNetwork.Level1Blocks
import all PhyloNetwork.Level1CF
import all PhyloNetwork.NMSCChain
import all PhyloNetwork.NMSCChain.AtRoot
import all PhyloNetwork.Testing.Combining
import all PhyloNetwork.Testing.Defs
import all PhyloNetwork.Testing.IID
import all PhyloNetwork.Testing.Limits
import all PhyloNetwork.Testing.MissingTaxa
import all PhyloNetwork.Testing.Tails
import all PhyloNetwork.Testing.Trinomial.Bridge
import all PhyloNetwork.Testing.Trinomial.CLT
import all PhyloNetwork.Testing.Trinomial.Gaussian
import all PhyloNetwork.Testing.Trinomial.Statistics
import all PhyloNetwork.Testing.Trinomial.Tests
import all PhyloNetwork.Testing.Trinomial.Whiten
import all PhyloNetwork.Wedge
import all Allman2011.AppendixA
import all Allman2011.AppendixC.Ac1Classes
import all Allman2011.AppendixC.FiveTaxa
import all Allman2011.AppendixC.Shapes
import all Allman2011.AppendixC.StarOneSplit
import all Allman2011.AppendixC.Tables
import all Allman2011.AppendixC.TwoSplits
import all Allman2011.Basic.Algebra.BigOperators.Group.List
import all Allman2011.Basic.Analysis.SpecialFunctions.Exp
import all Allman2011.Basic.Data.Fin.Basic
import all Allman2011.Basic.Data.Finset.Basic
import all Allman2011.Basic.Data.Fintype.Sigma
import all Allman2011.Basic.Data.Nat.Bitwise
import all Allman2011.Basic.Order.Interval.Finset.Nat
import all Allman2011.Bridge
import all Allman2011.Defs
import all Allman2011.Discussion
import all Allman2011.External.Cayley1857.Shapes
import all Allman2011.External.Steel1992.Quartets
import all Allman2011.External.Tavare1984.Formula
import all Allman2011.FiveTaxa.Balanced
import all Allman2011.FiveTaxa.Basic
import all Allman2011.FiveTaxa.Caterpillar
import all Allman2011.FiveTaxa.Explanations
import all Allman2011.FiveTaxa.Lemma4
import all Allman2011.FiveTaxa.Pseudocaterpillar
import all Allman2011.FourTaxa.Analysis
import all Allman2011.FourTaxa.Formulas
import all Allman2011.FourTaxa.Proposition3
import all Allman2011.Identifiability.Corollary10
import all Allman2011.Identifiability.Corollary6
import all Allman2011.Identifiability.FiveTaxa.Binary
import all Allman2011.Identifiability.FiveTaxa.Classes
import all Allman2011.Identifiability.FiveTaxa.Common
import all Allman2011.Identifiability.Lemma5
import all Allman2011.Identifiability.Proposition8
import all Allman2011.Identifiability.Quartets
import all Allman2011.Identifiability.Theorem9
import all Allman2011.Introduction.Equation1
import all Allman2011.Introduction.Proposition1
import all Allman2011.Model
import all Allman2011.Nonbinary.FourTaxa
import all Allman2011.Nonbinary.Limits
import all Allman2011.Nonbinary.Proposition11
import all Allman2011.Nonbinary.Theorem9
import all Allman2011.Nonbinary.Triples
import all Allman2011.Nonbinary.Unrooted
import all Allman2011.Rootings.Proofs
import all Allman2011.Rootings.Statements
import all Allman2011.Rootings.Support

/-!
# Axiom and dependency audit

Run with `lake env lean scripts/Audit.lean` after `lake build`.

For every numbered result of the paper, this prints the axioms it depends on and the results from
prior work (`External/`) that it uses, whether proved there or, in a conditional formalization,
assumed as hypotheses of its statement. It then checks every declaration of the library and the
theorems that Palomar's comparator checks. The run fails if any of them depends on an axiom other
than Lean's standard `propext`, `Classical.choice` and `Quot.sound` (a `sorry` shows up as the
axiom `sorryAx`). Its table of results is the source of the report's dependency table.

It also writes the *route* of every numbered result to `.lake/route_deps.tsv`: the other
numbered results that its proof uses, found by following the proof through the library's helper
lemmas and stopping at numbered results, together with the TeX label that the result's docstring
names in backticks. `route_check.py` (in the skill's `scripts/`) compares these routes with the
results that the paper's proofs cite.

The library's modules are imported with `import all`, which makes the proofs of their theorems
available: the module system does not export them otherwise. The traversal tests membership in a
precomputed set of the library's constants; looking up each constant's module instead
(`Environment.getModuleIdxFor?`) makes the interpreted script take minutes.

The libraries are this project's modules, every module under the root `Camus` but the Challenge,
and the libraries it requires (`isLibraryModule`), so that one run checks every axiom that a result
depends on. Keep one `import all` line per module of the libraries, each on its own line: a module
that is missing is still imported through the others, but without its proofs, and the audit then
misses the axioms and the routes inside them. CI checks the list.
-/

open Lean Elab Command

namespace Audit

/-- The results from prior work, with a short label: the theorems proved in `Camus/External/`, and
the results of lean4-phylogenetics that the paper takes from Baños (2019). The traversal stops at
them. -/
meta def externalResults : List (String × Name) :=
  [("Observation 2 (Warnow, Tabatabaee, Evans 2025)", ``External.WarnowTabatabaeeEvans.observation2),
   ("Support of the SNP quartets (Warnow, Tabatabaee, Evans 2025, Theorem 6)",
    ``External.WarnowTabatabaeeEvans.support_tendsto),
   ("Quartet trees of a binary species tree on four taxa (Allman, Degnan, Rhodes 2011, Section 4.1)",
    ``External.AllmanDegnanRhodes2011.four_unrootedDist_of_mem),
   ("The two other quartet trees (Allman, Degnan, Rhodes 2011, Section 4.1)",
    ``External.AllmanDegnanRhodes2011.four_unrootedDist_of_ne_of_isBinary),
   ("Quartet CFs of the components of a cycle under the NMSC (Banos 2019)",
    ``Phylogenetics.nmsc_quartetCF),
   ("Quartet CFs of four taxa in four components of a cycle under the NMSC (Banos 2019)",
    ``Phylogenetics.quartetCF_eq_of_components),
   ("The anomalous 3-cycle under the NMSC (Ane, Fogg, Allman, Banos, Rhodes 2024)",
    ``External.NMSC.net32_anomaly)]

/-- The numbered results of the paper, and its unnumbered claims, in the order of the paper. -/
meta def paperResults : List (String × Name) :=
  [("Def 1, every network is built on one of its trees", ``Camus.RootedNetwork.treeBased),
   ("Def 1, Q(N_r) is the union of the Q(t)", ``Camus.RootedNetwork.displays_iff_exists_builtOn),
   ("Def 1, networks built on T", ``Camus.RootedNetwork.BuiltOn.exists_anchored),
   ("Figure 1", ``Camus.Figure1.net_displays_iff),
   ("Lemma 1", ``Camus.lemma1),
   ("Lemma 1, second sentence", ``Camus.lemma1_union),
   ("Lemma 1, second sentence, edge families", ``Camus.DynamicProgramming.novel_disjoint_union),
   ("Lemma 2", ``Camus.lemma2),
   ("Lemma 2, edge families", ``Camus.EdgeAbove.target_unique),
   ("Def 4, the quartets satisfied by T + e", ``Camus.Realization.mem_novel_single_iff),
   ("Eq (1)", ``Camus.equation1),
   ("Eq (2)", ``Camus.DynamicProgramming.Array),
   ("Eq (3)", ``Camus.DynamicProgramming.s),
   ("Eq (4)", ``Camus.DynamicProgramming.equation4),
   ("Eq (5)", ``Camus.DynamicProgramming.equation5),
   ("Theorem 1", ``Camus.theorem1),
   ("Theorem 1, Definition 1's class", ``Camus.theorem1_builtOn),
   ("Sec 2.3, preprocessing", ``Camus.Complexity.preprocess_time),
   ("Sec 2.3, delta", ``Camus.Complexity.val_delta),
   ("Sec 2.3, delta in O(1)", ``Camus.Complexity.time_delta),
   ("Sec 2.3, the program computes M", ``Camus.Complexity.camus_array),
   ("Sec 2.3, running time", ``Camus.Complexity.camus_time),
   ("Sec 2.3, memory", ``Camus.Complexity.storedIntegers_bound),
   ("Sec 2.3, peak memory", ``Camus.Complexity.camus_memory),
   ("Sec 2.4, n - 1 reticulations", ``Camus.RootedNetwork.anchored_reticulation_bound),
   ("Sec 2.4, n - 1 reticulations, every network", ``Camus.RootedNetwork.reticulationCount_le),
   ("Sec 2.4, the restricted DP", ``Camus.BudgetDP.reticulation_restriction),
   ("Sec 2.4, backtracking", ``Camus.BudgetDP.trace_graph_optimal),
   ("Sec 2.4, the networks N_k", ``Camus.BudgetDP.backtracking_networks),
   ("Sec 2.4, Definition 1's class", ``Camus.BudgetDP.exact_graph_optimal_builtOn),
   ("Sec 2.4, the program computes M", ``Camus.Complexity.camusBudget_agrees),
   ("Sec 2.4, running time", ``Camus.Complexity.camusBudget_time),
   ("Sec 2.4, backtracking and its time", ``Camus.Complexity.camusBudgetNetworks_time),
   ("Sec 2.4, peak memory", ``Camus.Complexity.camusBudgetNetworks_memory),
   ("Sec 2.4, monotonicity fails (E5)", ``Camus.not_exactCountMonotone),
   ("Sec 2.4, at most k", ``Camus.atMostScore_mono),
   ("Sec 2.4, the stopping rule fails (E6)", ``Camus.not_exactStoppingRule),
   ("Sec 2.4, the stopping rule fails, at most k (E6)", ``Camus.not_atMostStoppingRule),
   ("Sec 3.2, uniqueness fails (E7)", ``Camus.not_uniqueOptimum),
   ("Sec 3.2, CAMUS may add an edge (E7)", ``Camus.camus_may_add_edge),
   ("Sec 3.2, identifiability fails (E7)", ``Camus.Counterexamples.shallow_not_identifiable),
   ("Sec 3.2, a deeper donor keeps the quartets (E7)", ``Camus.Realization.deeper_donor_displays),
   ("Sec 3.2, CAMUS may return the deeper network (E7)",
    ``Camus.Counterexamples.camus_may_return_deep),
   ("Sec 3.2, corrected", ``Camus.recovery),
   ("Sec 3.2, corrected, trees are identifiable", ``Camus.tree_identifiable),
   ("Sec 3.2, the ASTRAL step", ``Camus.astral_maximizer_tendsto),
   ("Sec 3.2, quartets determine the tree", ``Camus.PhyloTree.rootedIso_of_induced_eq),
   ("Sec 3.2, the pipeline always returns a network", ``Camus.pipeline_output_exists),
   ("Sec 3.2, the pipeline, corrected", ``Camus.pipeline_tendsto),
   ("Sec 3.2, the pipeline without identifiability (E7)", ``Camus.pipeline_outgroup_tendsto),
   ("Sec 3.2, corrected, in the site model", ``Camus.snp_recovery_tendsto),
   ("Sec 3.2, corrected, in probability", ``Camus.snp_correctedStatisticalConsistency),
   ("Sec 3.2, E7 in the site model", ``Camus.snp_deeperDonor_tendsto),
   ("Sec 3.2, E7 under every hypothesis, with an outgroup",
    ``Camus.Counterexamples.deeperDonor_meets_hypotheses),
   ("Sec 3.2, with an outgroup, every tree of N is a basis",
    ``Camus.RootedNetwork.BuiltOn.anchored_of_outgroup),
   ("Sec 3.2, a tree of N need not be a basis (E8)",
    ``Camus.Counterexamples.camus_output_not_rootAboveNet),
   ("Sec 3.3, quartet CFs of every four taxa under the NMSC", ``External.NMSC.Net.weakPattern),
   ("Sec 3.3, the filter returns Q(N_r) under the NMSC, without the anomaly",
    ``Camus.NMSC.nmsc_filterQuartets_support),
   ("Sec 3.3, the filter on an anomalous network (E9)", ``Camus.NMSC.anomaly_filterQuartets),
   ("Sec 3.3, ASTRAL's tree need not be displayed", ``Camus.NMSC.anomaly_astral),
   ("Sec 3.3, recovery under the NMSC", ``Camus.NMSC.nmsc_recovery_graph),
   ("Sec 3.3, recovery under the NMSC through every tree", ``Camus.NMSC.nmsc_recovery_builtOn),
   ("Sec 3.3, the trees of the graph of N are its displayed trees",
    ``Camus.NMSC.builtOn_clades_iff),
   ("Sec 3.3, recovery under the NMSC through every displayed tree",
    ``Camus.NMSC.nmsc_recovery_displayed),
   ("Sec 3.3, the pipeline through one of the underlying trees",
    ``Camus.NMSC.nmsc_recovery_underlying),
   ("Sec 3.3, the NMSC does not depend on the order of the sides of a cycle",
    ``External.NMSC.Net.SideSwap.geneTreeDist_eq),
   ("Sec 3.3, the region of the anomaly of the 3-cycle (E9)", ``External.NMSC.net32_anomalous_iff),
   ("Sec 3.3, the filter in the region of the anomaly (E9)", ``Camus.NMSC.net32On_filterQuartets),
   ("Sec 3.3, the filter outside the region of the anomaly (E9)",
    ``Camus.NMSC.net32On_filterQuartets_regular),
   ("Sec 3.3, the anomaly in every network (E9)", ``External.NMSC.Net.Cycle.anomalous_iff_of_anomalous),
   ("Sec 3.3, the filter drops Q(N_r) iff the anomaly holds (E9)", ``Camus.NMSC.anomalous_drop_iff),
   ("Sec 3.3, the filter on the boundary of the anomaly (E9)",
    ``Camus.NMSC.not_ae_filterQuartets_of_equal),
   ("Sec 3.3, uniqueness fails under the NMSC (E7)", ``Camus.NMSC.nmsc_uniqueness_counterexample),
   ("Sec 3.4, Algorithm 1", ``Camus.Algorithm1.filterQuartets_mono),
   ("Sec 3.4, threshold as a ratio", ``Camus.retainSecond_iff_ratio),
   ("Sec 3.3, the MSC pattern", ``Camus.Coalescent.msc_pattern),
   ("Sec 3.4, filtering under the MSC", ``Camus.Coalescent.msc_filterQuartets),
   ("Sec 3.4, filtering under the MSC, for sampled gene trees",
    ``Camus.Coalescent.msc_filterQuartets_genes),
   ("Sec 3.4, filtering keeps q2 when p2 > p3", ``Camus.Coalescent.filterBlock_keeps_second)]

/-- The theorems that Palomar's comparator checks (`theorem_names` of
`palomar/Camus/comparator.json`), as the Solution restates them. -/
meta def solutionResults : List Name :=
  [``CamusChallenge.theorem1, ``CamusChallenge.exists_array_trace,
   ``CamusChallenge.tree_displays_iff, ``CamusChallenge.edgeWeight_eq,
   ``CamusChallenge.definition1_reduction, ``CamusChallenge.builtOn_not_anchored,
   ``CamusChallenge.reticulation_restriction, ``CamusChallenge.exists_budget_traces,
   ``CamusChallenge.not_exactCountMonotone, ``CamusChallenge.not_exactStoppingRule,
   ``CamusChallenge.not_atMostStoppingRule, ``CamusChallenge.not_uniqueOptimum,
   ``CamusChallenge.recovery, ``CamusChallenge.tree_identifiable,
   ``CamusChallenge.recovery_needs_identifiable]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Whether `m` is a module of the libraries: under the root `Camus` (`Basic/`, `External/`, the
paper's library and the Solution), but not the Challenge; and the libraries that this repository
requires, lean4-phylogenetics, lean4-phylo-network and lean4-allman2011. -/
meta def isLibraryModule (m : Name) : Bool :=
  ((`Camus).isPrefixOf m && m != `Camus.Challenge) || (`Phylogenetics).isPrefixOf m ||
    (`PhyloNetwork).isPrefixOf m || (`Allman2011).isPrefixOf m

/-- The constants declared in the library. -/
meta def libraryConstants (env : Environment) : NameSet := Id.run do
  let mut s : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if isLibraryModule m then
      for c in d.constNames do
        s := s.insert c
  return s

/-- The constants used by the type and the value of `c`. -/
meta def usedConstants (env : Environment) (c : Name) : Array Name :=
  match env.find? c with
  | some (.thmInfo t) => t.type.getUsedConstants ++ t.value.getUsedConstants
  | some (.defnInfo d) => d.type.getUsedConstants ++ d.value.getUsedConstants
  | some (.opaqueInfo o) => o.type.getUsedConstants ++ o.value.getUsedConstants
  | some (.inductInfo i) => i.type.getUsedConstants ++ i.ctors.toArray
  | some ci => ci.type.getUsedConstants
  | none => #[]

/-- The external results reached from `root` through constants of the library, without looking
inside the proofs of the external results themselves. `deps` caches the constants of the library
that each constant uses, across calls. -/
meta def externalUses (env : Environment) (library : NameSet) (deps : NameMap (Array Name))
    (root : Name) :
    List Name × NameMap (Array Name) := Id.run do
  let externals := externalResults.map (·.2)
  let mut deps := deps
  let mut visited : NameSet := {}
  let mut stack : List Name := [root]
  let mut found : NameSet := {}
  while true do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if visited.contains c then continue
      visited := visited.insert c
      if c != root && externals.contains c then
        found := found.insert c
        continue
      let ds := match deps.find? c with
        | some ds => ds
        | none => (usedConstants env c).filter library.contains
      deps := deps.insert c ds
      for d in ds do
        if !visited.contains d then stack := d :: stack
  return (externalResults.filterMap fun (_, n) => if found.contains n then some n else none, deps)

/-- Where `#audit` writes the routes, relative to the project root (`.lake/` is not committed). -/
meta def routeFile : System.FilePath := ".lake/route_deps.tsv"

/-- The numbered results that the proof of `root` uses: those reached from it through constants
of the library, without looking inside the proofs of numbered results themselves. -/
meta def resultUses (env : Environment) (library results : NameSet) (root : Name) :
    Array Name := Id.run do
  let mut visited : NameSet := {}
  let mut stack : List Name := (usedConstants env root).toList
  let mut found : Array Name := #[]
  while true do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if visited.contains c || c == root then continue
      visited := visited.insert c
      if results.contains c then
        found := found.push c
        continue
      if !library.contains c then continue
      for d in usedConstants env c do
        if !visited.contains d then stack := d :: stack
  return found

/-- The code spans of the docstring of `c` that contain no space or comma: the candidates for its
TeX label. -/
meta def docLabels (env : Environment) (c : Name) : IO (Array String) := do
  let some doc ← findDocString? env c | return #[]
  let mut out : Array String := #[]
  let mut inside := false
  for part in doc.splitOn "`" do
    if inside && !part.isEmpty && !part.any (fun ch => ch.isWhitespace || ch == ',') then
      out := out.push part
    inside := !inside
  return out

elab "#audit" : command => do
  let env ← getEnv
  let mut bad : Array Name := #[]
  let library := libraryConstants env
  let mut deps : NameMap (Array Name) := {}
  let mut rows : Array String := #["| Result | Lean | Results from prior work used | Axioms |",
    "| --- | --- | --- | --- |"]
  for (label, n) in paperResults do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
    let (uses, deps') := externalUses env library deps n
    deps := deps'
    let usesStr := if uses.isEmpty then "–" else ", ".intercalate (uses.map fun u => s!"`{u}`")
    let axStr := ", ".intercalate (axs.toList.map toString)
    rows := rows.push s!"| {label} | `{n}` | {usesStr} | {axStr} |"
  for n in solutionResults ++ externalResults.map (·.2) do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
  -- Every declaration of the library, including private and auxiliary ones.
  for c in library do
    let axs ← liftCoreM <| collectAxioms c
    if axs.any (!standardAxioms.contains ·) then bad := bad.push c
  -- The routes: for each numbered result, its docstring's labels and the results it uses.
  let results : NameSet := paperResults.foldl (fun s p => s.insert p.2) {}
  let mut routes : Array String := #[]
  for (label, n) in paperResults do
    let labels ← docLabels env n
    let uses := resultUses env library results n
    routes := routes.push (s!"{label}\t{n}\t{",".intercalate labels.toList}\t" ++
      ",".intercalate (uses.map toString).toList)
  IO.FS.createDirAll ".lake"
  IO.FS.writeFile routeFile ("\n".intercalate routes.toList ++ "\n")
  logInfo ("\n".intercalate rows.toList ++
    s!"\n\nChecked {library.size} declarations of the library: " ++
    (if bad.isEmpty then "all use only the standard axioms." else "see the error."))
  unless bad.isEmpty do
    throwError m!"non-standard axioms used by: {bad}"

end Audit

#audit
