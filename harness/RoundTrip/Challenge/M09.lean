import Mathlib
import Development.AbelianVarietyTheory.Definitions.Foundations.SecondCountableAndT2LocalField

open MeasureTheory ValuativeRel Matrix Topology
open scoped NNReal ENNReal Pointwise

noncomputable section
namespace GlobalTheory.SplitFlip
open GlobalTheory.SplitWeil GlobalTheory.SplitWeil.Model

variable {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem mem_KO_iff (g : GL n k) :
    g ∈ KO k n ↔ (∀ i j, g.val i j ∈ 𝒪[k]) ∧ ∀ i j, (g⁻¹).val i j ∈ 𝒪[k] := sorry

theorem isEmbedding_val_GL : IsEmbedding (fun g : GL n k => g.val) := sorry

instance t2Space_general_linear_group : T2Space (GL n k) := sorry

instance secondCountable_GL : SecondCountableTopology (GL n k) := sorry

instance locallyCompact_GL : LocallyCompactSpace (GL n k) := sorry

omit [DecidableEq n] in
theorem isOpen_intMatrix {m : Type*} [Fintype m] : IsOpen {A : Matrix m n k | ∀ i j, A i j ∈ 𝒪[k]} := sorry

omit [DecidableEq n] [Fintype n] in
theorem isCompact_intMatrix {m : Type*} : IsCompact {A : Matrix m n k | ∀ i j, A i j ∈ 𝒪[k]} := sorry

theorem isOpen_KO : IsOpen (KO k n : Set (GL n k)) := sorry

theorem isCompact_KO : IsCompact (KO k n : Set (GL n k)) := sorry

omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] in

def diagGL (c : n → kˣ) : GL n k :=
  ⟨diagonal fun i => (c i : k), diagonal fun i => ((c i)⁻¹ : kˣ), by simp [diagonal_mul_diagonal],
    by simp [diagonal_mul_diagonal]⟩

omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] in
@[simp] theorem diagGL_val (c : n → kˣ) : (diagGL c).val = diagonal fun i => (c i : k) := sorry

omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] in
theorem det_diagGL (c : n → kˣ) : Matrix.GeneralLinearGroup.det (diagGL c) = ∏ i, c i := sorry

omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] in

def diagHom : (n → kˣ) →* GL n k where
  toFun := diagGL
  map_one' := Units.ext (by simp)
  map_mul' c c' := Units.ext (by simp [diagonal_mul_diagonal])

omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] in

theorem hom_eq_one_of_center (Δ : GL n k →* ℝ≥0) (hc : ∀ g, (∀ h, g * h = h * g) → Δ g = 1) (g : GL n k) :
    Δ g = 1 := sorry

variable [MeasurableSpace k] [BorelSpace k]

instance borel_GL : BorelSpace (GL n k) := sorry

instance isMulRightInvariant_of_haar (μ : Measure (GL n k)) [μ.IsHaarMeasure] : μ.IsMulRightInvariant := sorry

def haarVol (J : Subgroup (GL n k)) : Measure (GL n k) :=
  ((Measure.haar : Measure (GL n k)) J)⁻¹ • Measure.haar

theorem haar_ne_zero_ne_top (μ : Measure (GL n k)) [μ.IsHaarMeasure] {J : Subgroup (GL n k)}
    (ho : IsOpen (J : Set (GL n k))) (hK : J ≤ KO k n) : μ J ≠ 0 ∧ μ J ≠ ⊤ := sorry

theorem isHaarMeasure_haarVol {J : Subgroup (GL n k)} (ho : IsOpen (J : Set (GL n k))) (hK : J ≤ KO k n) :
    (haarVol J).IsHaarMeasure := sorry

theorem haarVol_self {J : Subgroup (GL n k)} (ho : IsOpen (J : Set (GL n k))) (hK : J ≤ KO k n) :
    haarVol J J = 1 := sorry

theorem eq_haarVol (μ : Measure (GL n k)) [μ.IsHaarMeasure] {J : Subgroup (GL n k)}
    (ho : IsOpen (J : Set (GL n k))) (hK : J ≤ KO k n) (h1 : μ J = 1) : μ = haarVol J := sorry

instance isHaarMeasure_haarVol_KO : (haarVol (KO k n)).IsHaarMeasure := sorry

end GlobalTheory.SplitFlip
