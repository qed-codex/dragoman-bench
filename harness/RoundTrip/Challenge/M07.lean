import ReciprocityTheory.ReductiveGroups.ArithmeticGeometry.BirationalGeometry.ToroidalCompactification.Splits
import ReciprocityTheory.ReductiveGroups.ArithmeticGeometry.ExtensionDescent.OLinBaseChangeSt

noncomputable section

namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi
open scoped CategoryTheory.Obj

def QkPullExistsSt : Prop :=
  ∀ (R R' : Type) [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] (φ : R →+* R') (D : Out.DegPre R)
    (D' : Out.DegPre R') (hD : Out.IsPullDeg φ D D') (F : Type) [Field F] [Algebra (FractionRing R) F]
    [Algebra (FractionRing R') F],
    (∀ r : R, algebraMap (FractionRing R) F (algebraMap R (FractionRing R) r) =
      algebraMap (FractionRing R') F (algebraMap R' (FractionRing R') (φ r))) →
    ∀ (k : ℕ) (p' : Out.QkPt D' F k), ∃ p : Out.QkPt D F k, p'.y = hD.xe.symm p.y ∧ Out.IsPullGtF φ hD F p.g p'.g

def PolOActPullSt : Prop :=
  ∀ (S S' : Scheme.{0}) (f : S' ⟶ S) (P : Out.PolAV S) (P' : Out.PolAV S') (g : P'.A.left ⟶ P.A.left),
    IsGrpPullback P'.A P.A f g → LBIso (P.L.pull g) P'.L →
    ∀ (O : Type) [CommRing O] [StarRing O] (o : P.OAct O), ∃ o' : P'.OAct O,
      ∀ a, (o'.act a).left ≫ g = g ≫ (o.act a).left

section Grp

variable {S S' : Scheme.{0}}

theorem IsGrpPullback.congr {G : Over S} {G' : Over S'} [GrpObj G] [GrpObj G'] {f f' : S' ⟶ S} {φ φ' : G'.left ⟶ G.left}
    (h : IsGrpPullback G' G f φ) (e : f = f') (e' : φ = φ') : IsGrpPullback G' G f' φ' := sorry

theorem isGrpPullback_of_iso {G₁ G₂ : Over S} [GrpObj G₁] [GrpObj G₂] (e : G₁ ≅ G₂) [IsMonHom e.hom] :
    IsGrpPullback G₁ G₂ (𝟙 S) e.hom.left := sorry

theorem grpPullback_iso {G : Over S} {G₁ G₂ : Over S'} [GrpObj G] [GrpObj G₁] [GrpObj G₂] {f : S' ⟶ S}
    {φ₁ : G₁.left ⟶ G.left} {φ₂ : G₂.left ⟶ G.left} (h₁ : IsGrpPullback G₁ G f φ₁) (h₂ : IsGrpPullback G₂ G f φ₂) :
    ∃ e : G₁ ≅ G₂, IsMonHom e.hom ∧ e.hom.left ≫ φ₂ = φ₁ := sorry

end Grp

section Iso

variable {X Y Y' : Scheme.{0}}

def chartPullSame (L : LB X) {K : Type} [Fintype K] (φ' : K → (Y' ⟶ X)) (φ : K → (Y ⟶ X)) (ε : K → ℤ) (h : Y' ⟶ Y)
    (hc : ∀ k, φ' k = h ≫ φ k) : ChartPull (LB.LinComb L φ' ε) (LB.LinComb L φ ε) h :=
  have le : ∀ j : K → L.ι, LB.wchart L φ' j ≤ h ⁻¹ᵁ LB.wchart L φ j := fun j y hy => Set.mem_iInter.2 fun k => by
    have : φ' k y ∈ L.U (j k) := Set.mem_iInter.1 hy k
    rw [hc] at this; exact this
  { idx := fun j => j
    le := le
    g := fun y j j' hj hj' => by
      refine (gm_linComb L φ' ε (𝟙 Y') y j j' hj hj').trans (Eq.trans (Finset.prod_congr rfl fun k _ => ?_)
        (gm_linComb L φ ε h y _ _ (le j hj) (le j' hj')).symm)
      rw [Category.id_comp, hc] }

def chartPullId (L : LB X) : ChartPull L L (𝟙 X) := ⟨fun i => i, fun _ _ h => h, fun _ _ _ _ _ => rfl⟩

def chartPullUnpull (L : LB X) (F : X ⟶ X) (e : F = 𝟙 X) : ChartPull L (L.pull F) (𝟙 X) where
  idx i := fun _ => i
  le i y hy := by subst e; exact mem_pull.2 hy
  g y i j hi hj := by
    subst e
    exact ((gm_pull_g L (𝟙 X) (𝟙 X) y (fun _ => i) (fun _ => j) (mem_pull.2 hi) (mem_pull.2 hj)).trans
      (by rw [Category.id_comp])).symm

private lemma res_res_toroidal_compactification {A : Scheme.{0}} {U V W : A.Opens} (h1 : W ≤ V) (h2 : V ≤ U) (u : Γ(A, U)ˣ) :
    res h1 (res h2 u) = res (h1.trans h2) u := sorry

theorem pull_isLB {L : LB X} (hL : L.IsLB) (F : Y ⟶ X) : (L.pull F).IsLB := sorry

private lemma res_mul_inv_mul_of_eq {A : Scheme.{0}} {U V : A.Opens} (h : V ≤ U) (x y z w : Γ(A, U)ˣ)
    (hx : x = y * z⁻¹ * w) : res h x = res h y * (res h z)⁻¹ * res h w := sorry

private lemma inv_eq_mul_inv_mul_inv_of_eq_mul_inv_mul {G : Type*} [CommGroup G] (x a b y : G) (h : x = a * b⁻¹ * y) :
    x⁻¹ = b * a⁻¹ * y⁻¹ := sorry

theorem LBIso.symm {A B : LB X} (H : LBIso A B) : LBIso B A := sorry

theorem LBIso.trans {A B C : LB X} (hA : A.IsLB) (hB : B.IsLB) (hC : C.IsLB) (H : LBIso A B) (H' : LBIso B C) :
    LBIso A C := sorry

private lemma germ_app_presheaf_map_eq_germ_app {A B : Scheme.{0}} (f : A ⟶ B) (y : A) {U V : B.Opens} (hVU : V ≤ U)
    (hy : f y ∈ V) (a : Γ(B, U)) :
    (A.presheaf.germ (f ⁻¹ᵁ V) y hy).hom ((f.app V).hom ((B.presheaf.map (homOfLE hVU).op).hom a)) =
      (A.presheaf.germ (f ⁻¹ᵁ U) y (hVU hy)).hom ((f.app U).hom a) := sorry

private lemma germ_app_app_eq_germ_app_comp {A B C : Scheme.{0}} (r : A ⟶ B) (h : B ⟶ C) (y : A) (W : C.Opens)
    (hy : h (r y) ∈ W) (a : Γ(C, W)) :
    (A.presheaf.germ (r ⁻¹ᵁ h ⁻¹ᵁ W) y hy).hom ((r.app (h ⁻¹ᵁ W)).hom ((h.app W).hom a)) =
      (A.presheaf.germ ((r ≫ h) ⁻¹ᵁ W) y hy).hom (((r ≫ h).app W).hom a) := sorry

private lemma gm_res_toroidal_compactification {A B : Scheme.{0}} (f : A ⟶ B) (y : A) {U V : B.Opens} (hVU : V ≤ U)
    (hy : f y ∈ V) (u : Γ(B, U)ˣ) : gm f y V (res hVU u) = gm f y U u := sorry

theorem gm_corr {Z : Scheme.{0}} (L : LB X) {φ φ' : PUnit → (Y ⟶ X)} {ε ε' : PUnit → ℤ} {t : LB.Gen (LB.LinComb L φ ε)}
    {t' : LB.Gen (LB.LinComb L φ' ε')} (h : LB.Gen.Corr L φ ε φ' ε' t t') (r : Z ⟶ Y) (z : Z) (j : L.ι)
    (h₁ : r z ∈ LB.wchart L φ (fun _ => j)) (h₂ : r z ∈ LB.wchart L φ' (fun _ => j)) :
    gm r z (LB.wchart L φ (fun _ => j)) (t.s (fun _ => j)) = gm r z (LB.wchart L φ' (fun _ => j)) (t'.s (fun _ => j)) := sorry

theorem gm_pullGen {Z Z' : Scheme.{0}} (L : LB X) {K : Type} [Fintype K] (φ : K → (Y ⟶ X)) (ε : K → ℤ)
    (t : LB.Gen (LB.LinComb L φ ε)) (h : Z ⟶ Y) (r : Z' ⟶ Z) (z : Z') (j : K → L.ι)
    (hz : r z ∈ LB.wchart L (fun k => h ≫ φ k) j) :
    gm r z (LB.wchart L (fun k => h ≫ φ k) j) ((LB.pullGen L φ ε t h).s j) = gm (r ≫ h) z (LB.wchart L φ j) (t.s j) := sorry

end Iso

section Field

variable {F : Type} [Field F] {X : Scheme.{0}}

def toStk (z : Sp F) : F →+* (Sp F).presheaf.stalk z :=
  ((Sp F).presheaf.germ ⊤ z trivial).hom.comp (Scheme.ΓSpecIso (CommRingCat.of F)).inv.hom

theorem top_le_iff_mem (x : Sp F ⟶ X) (U : X.Opens) (z : Sp F) : ⊤ ≤ x ⁻¹ᵁ U ↔ x z ∈ U := sorry

theorem toStk_valF (x : Sp F ⟶ X) (U : X.Opens) (z : Sp F) (h : x z ∈ U) (a : Γ(X, U)ˣ) :
    toStk z (valF x U a.val) = (gm x z U a).val := sorry

variable {B B' B₀ : Scheme.{0}} {M : LB B} {M' : LB B'} {M₀ : LB B₀} {K : Type} [Fintype K] {ε : K → ℤ}

theorem genRel_iff {φ : B ⟶ B₀} (w : LB.Iso M (M₀.pull φ)) {pt : K → (Sp F ⟶ B)} {pt₀ : K → (Sp F ⟶ B₀)}
    (t : LB.Gen (LB.LinComb M pt ε)) (t₀ : LB.Gen (LB.LinComb M₀ pt₀ ε)) (x : F) (z : Sp F) :
    GenRel w t t₀ x ↔ (∀ k, pt k ≫ φ = pt₀ k) ∧ ∀ (j : K → M.ι) (j₀ : K → M₀.ι), (∀ k, φ (pt k z) ∈ M₀.U (j₀ k)) →
      (∀ k, pt k z ∈ M.U (j k)) →
      ((∏ k, gw w (pt k) z (j₀ k) (j k) ^ ε k) * gm (𝟙 _) z (LB.wchart M pt j) (t.s j)).val =
        toStk z x * (gm (𝟙 _) z (LB.wchart M₀ pt₀ j₀) (t₀.s j₀)).val := sorry

theorem genRel_transfer {φ : B ⟶ B₀} {Φ : B' ⟶ B} {w : LB.Iso M (M₀.pull φ)} {wD : LB.Iso M' (M.pull Φ)}
    {w' : LB.Iso M' (M₀.pull (Φ ≫ φ))} (T : Tri w wD w') (hM : M.IsLB) (hM' : M'.IsLB) {pt : K → (Sp F ⟶ B)}
    {pt' : K → (Sp F ⟶ B')} {pt₀ : K → (Sp F ⟶ B₀)} (hc : ∀ k, pt' k ≫ Φ = 𝟙 _ ≫ pt k)
    {t : LB.Gen (LB.LinComb M pt ε)} {t' : LB.Gen (LB.LinComb M' pt' ε)} (H : PMaps wD pt' pt ε t' t (𝟙 _))
    (t₀ : LB.Gen (LB.LinComb M₀ pt₀ ε)) (x : F) : GenRel w t t₀ x ↔ GenRel w' t' t₀ x := sorry

end Field

end ReciprocityTheory.ChartRestriction.G.Geo.Tor
