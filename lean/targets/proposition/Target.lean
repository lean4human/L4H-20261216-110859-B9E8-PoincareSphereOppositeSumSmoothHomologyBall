import Mathlib.Analysis.Complex.Basic
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

open AlgebraicTopology Manifold
open scoped ContDiff Manifold

abbrev P37145 := {z : Fin 3 → ℂ //
  (z 0)^2 + (z 1)^3 + (z 2)^5 = 0 ∧ ∑ i, ‖z i‖^2 = 1}

noncomputable def group37145 (R : Type) [CommRing R] (X : TopCat.{0}) (j : ℕ) :
    ModuleCat.{0} R :=
  ((singularHomologyFunctor (ModuleCat R) j).obj (ModuleCat.of R R)).obj X

def pattern37145 (R : Type) [CommRing R] (X : TopCat.{0}) (D : Set ℕ) : Prop :=
  ∀ j, (j ∈ D → Nonempty (group37145 R X j ≃ₗ[R] R)) ∧
    (j ∉ D → Subsingleton (group37145 R X j))

abbrev E37145 := EuclideanSpace ℝ (Fin 3)

def wishpool_target_prop : Prop :=
  ∃ f : E37145 → P37145, Topology.IsOpenEmbedding f ∧
    let U := f '' Metric.ball 0 1
    let V := f '' Metric.sphere 0 1
    let W := {p : P37145 × ℝ // p.1 ∉ U ∧ p.2 ∈ Set.Icc 0 1}
    let D : Set W := {p | p.val.2 = 0 ∨ p.val.2 = 1 ∨ p.val.1 ∈ V}
    CompactSpace W ∧ pattern37145 ℤ (TopCat.of W) {0} ∧
      ∃ a : ChartedSpace (EuclideanHalfSpace 4) W,
        letI := a
        IsManifold (𝓡∂ 4) ∞ W ∧ (𝓡∂ 4).boundary W = D