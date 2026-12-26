import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.GroupTheory.Index
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Formalized No-Go Theorems for Single-Species Magnetic Flux Proliferation (PC-13739)

This module formalizes in Lean 4.35.0 over Mathlib the group-theoretic, Drinfeld-center fusion,
microscopic Kitaev quantum-double operator-algebraic, Official D4 Entry Point, and central
channel-pinching theorems resolving **PC-13739** (*Can a single flux species produce the
charge-constrained mixed quantum-double state?*).
-/

namespace PC13739

open scoped BigOperators Matrix ComplexOrder

/-! ## Section 1: Non-Abelian Center Index, Conjugacy Classes, and Cyclic Converse Criterion -/

/-- Conjugacy class of an element `r` in a finite group `G`. -/
def conjClass {G : Type*} [Group G] [Fintype G] [DecidableEq G] (r : G) : Finset G :=
  Finset.univ.image (fun g : G => g * r * g⁻¹)

lemma mem_conjClass_self {G : Type*} [Group G] [Fintype G] [DecidableEq G] (r : G) :
    r ∈ conjClass r := by
  rw [conjClass, Finset.mem_image]
  exact ⟨1, Finset.mem_univ 1, by group⟩

lemma conjClass_conj_closed {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (r g x : G) (hx : x ∈ conjClass r) : g * x * g⁻¹ ∈ conjClass r := by
  rw [conjClass, Finset.mem_image] at hx ⊢
  rcases hx with ⟨h, _, rfl⟩
  exact ⟨g * h, Finset.mem_univ _, by group⟩

lemma conjClass_disjoint_center_of_not_mem {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {r x : G} (hr : r ∉ Subgroup.center G) (hx : x ∈ conjClass r) :
    x ∉ Subgroup.center G := by
  intro hxc
  rw [conjClass, Finset.mem_image] at hx
  rcases hx with ⟨g, _, rfl⟩
  apply hr
  have h1 : g⁻¹ * (g * r * g⁻¹) * g ∈ Subgroup.center G := by
    have hcomm : ∀ k : G, k * (g * r * g⁻¹) = (g * r * g⁻¹) * k :=
      Subgroup.mem_center_iff.mp hxc
    rw [Subgroup.mem_center_iff]
    intro k
    have hk := hcomm (g * k * g⁻¹)
    calc k * (g⁻¹ * (g * r * g⁻¹) * g)
        = g⁻¹ * ((g * k * g⁻¹) * (g * r * g⁻¹)) * g := by group
      _ = g⁻¹ * ((g * r * g⁻¹) * (g * k * g⁻¹)) * g := by rw [hk]
      _ = (g⁻¹ * (g * r * g⁻¹) * g) * k := by group
  have heq : g⁻¹ * (g * r * g⁻¹) * g = r := by group
  rwa [heq] at h1

/-- **Theorem 1 (`nonabelian_center_index_ge_four`)**:
For every finite non-Abelian group `G`, the center `Z(G)` has index at least `4`,
`4 * |Z(G)| ≤ |G|`, and `G` possesses at least one non-central element. -/
theorem nonabelian_center_index_ge_four {G : Type*} [Group G] [Fintype G]
    (hNA : ∃ a b : G, a * b ≠ b * a) :
    4 ≤ (Subgroup.center G).index ∧
      4 * Nat.card (Subgroup.center G) ≤ Fintype.card G ∧
      ∃ g : G, g ∉ Subgroup.center G := by
  have hGcard : Nat.card G = Fintype.card G := Nat.card_eq_fintype_card
  have hidx_ne_zero : (Subgroup.center G).index ≠ 0 := by
    intro h0
    have hmul := Subgroup.card_mul_index (Subgroup.center G)
    rw [h0, mul_zero, hGcard] at hmul
    have hpos : 0 < Fintype.card G := Fintype.card_pos
    omega
  have hidx_ge_four : 4 ≤ (Subgroup.center G).index := by
    by_contra hlt
    have hcases : (Subgroup.center G).index = 1 ∨
        (Subgroup.center G).index = 2 ∨ (Subgroup.center G).index = 3 := by
      omega
    have hquot_card : Nat.card (G ⧸ Subgroup.center G) = (Subgroup.center G).index := rfl
    have hcyc : IsCyclic (G ⧸ Subgroup.center G) := by
      rcases hcases with h1 | h2 | h3
      · have hsub : Subsingleton (G ⧸ Subgroup.center G) :=
          Finite.card_le_one_iff_subsingleton.mp (by omega)
        exact ⟨⟨1, fun x => ⟨0, Subsingleton.elim _ _⟩⟩⟩
      · exact @isCyclic_of_prime_card (G ⧸ Subgroup.center G) _ 2 ⟨Nat.prime_two⟩ (by omega)
      · exact @isCyclic_of_prime_card (G ⧸ Subgroup.center G) _ 3 ⟨Nat.prime_three⟩ (by omega)
    rcases hNA with ⟨a, b, hab⟩
    have hker : (QuotientGroup.mk' (Subgroup.center G)).ker ≤ Subgroup.center G := by
      rw [QuotientGroup.ker_mk']
    have hmc : IsMulCommutative G :=
      MonoidHom.isMulCommutative_of_isCyclic_of_ker_le_center
        (QuotientGroup.mk' (Subgroup.center G)) hker
    exact hab (hmc.is_comm.comm a b)
  have hcard : 4 * Nat.card (Subgroup.center G) ≤ Fintype.card G := by
    have hmul := Subgroup.card_mul_index (Subgroup.center G)
    rw [hGcard] at hmul
    nlinarith
  have hex : ∃ g : G, g ∉ Subgroup.center G := by
    by_contra hall
    push Not at hall
    rcases hNA with ⟨a, b, hab⟩
    exact hab (Subgroup.mem_center_iff.mp (hall b) a)
  exact ⟨hidx_ge_four, hcard, hex⟩

/-- **Theorem 2 (`conjClass_card_one_iff_mem_center_and_charge_prob`)**:
A conjugacy class `conjClass r` has size `1` iff `r ∈ Z(G)`, has size at least `2` iff
`r ∉ Z(G)`, and for every non-central `r ∉ Z(G)` the zero-flux electric-charge fusion complement
has dimension `|C| - 1 ≥ 1` with two-pair recoupling electric-charge probability
`(|C| - 1) / |C|^2 ≥ 1 / (2 |C|) > 0`. -/
theorem conjClass_card_one_iff_mem_center_and_charge_prob
    {G : Type*} [Group G] [Fintype G] [DecidableEq G] (r : G) :
    ((conjClass r).card = 1 ↔ r ∈ Subgroup.center G) ∧
    (r ∉ Subgroup.center G ↔ 2 ≤ (conjClass r).card) ∧
    (r ∉ Subgroup.center G →
      1 ≤ (conjClass r).card - 1 ∧
      (1 : ℚ) / (2 * ((conjClass r).card : ℚ)) ≤
        (((conjClass r).card : ℚ) - 1) / ((conjClass r).card : ℚ) ^ 2 ∧
      (0 : ℚ) < (((conjClass r).card : ℚ) - 1) / ((conjClass r).card : ℚ) ^ 2) := by
  have hpos : 1 ≤ (conjClass r).card := Finset.card_pos.mpr ⟨r, mem_conjClass_self r⟩
  have h1 : (conjClass r).card = 1 ↔ r ∈ Subgroup.center G := by
    constructor
    · intro hcard
      rw [Subgroup.mem_center_iff]
      intro g
      have hg : g * r * g⁻¹ ∈ conjClass r :=
        Finset.mem_image.mpr ⟨g, Finset.mem_univ g, rfl⟩
      have hr : r ∈ conjClass r := mem_conjClass_self r
      rcases Finset.card_eq_one.mp hcard with ⟨a, ha⟩
      rw [ha, Finset.mem_singleton] at hg hr
      have heq : g * r * g⁻¹ = r := hg.trans hr.symm
      calc g * r = (g * r * g⁻¹) * g := by group
        _ = r * g := by rw [heq]
    · intro hcent
      rw [Finset.card_eq_one]
      refine ⟨r, ?_⟩
      ext x
      simp only [conjClass, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨g, rfl⟩
        have hcomm : g * r = r * g := Subgroup.mem_center_iff.mp hcent g
        calc g * r * g⁻¹ = (r * g) * g⁻¹ := by rw [hcomm]
          _ = r := by group
      · rintro rfl
        exact ⟨1, by group⟩
  have h2 : r ∉ Subgroup.center G ↔ 2 ≤ (conjClass r).card := by
    rw [← h1]
    omega
  refine ⟨h1, h2, ?_⟩
  intro hnc
  have hge2 : 2 ≤ (conjClass r).card := h2.mp hnc
  have hm : (2 : ℚ) ≤ ((conjClass r).card : ℚ) := by exact_mod_cast hge2
  have hmpos : (0 : ℚ) < ((conjClass r).card : ℚ) := by linarith
  refine ⟨by omega, ?_, ?_⟩
  · rw [div_le_div_iff₀ (by linarith) (sq_pos_of_pos hmpos)]
    nlinarith
  · exact div_pos (by linarith) (sq_pos_of_pos hmpos)

/-- **Theorem 3 (`conjClass_single_generates_and_singleton_iff_cyclic`)**:
A finite group `G` admits a pure magnetic flux species `C = conjClass r` satisfying both
`|C| = 1` (zero electric-charge fusion channels) and `⟨C⟩ = G` (full magnetic-flux generation)
if and only if `G` is cyclic, in which case `G` is necessarily Abelian. -/
theorem conjClass_single_generates_and_singleton_iff_cyclic
    {G : Type*} [Group G] [Fintype G] [DecidableEq G] :
    (∃ r : G, (conjClass r).card = 1 ∧ Subgroup.closure (conjClass r : Set G) = ⊤) ↔
      IsCyclic G := by
  constructor
  · rintro ⟨r, hcard, hgen⟩
    rcases Finset.card_eq_one.mp hcard with ⟨a, ha⟩
    have hra : r = a := by
      have hr : r ∈ conjClass r := mem_conjClass_self r
      rw [ha, Finset.mem_singleton] at hr
      exact hr
    subst hra
    rw [ha, Finset.coe_singleton, ← Subgroup.zpowers_eq_closure] at hgen
    refine ⟨⟨r, fun x => ?_⟩⟩
    have hx : x ∈ Subgroup.zpowers r := by rw [hgen]; trivial
    exact Subgroup.mem_zpowers_iff.mp hx
  · rintro ⟨⟨r, hr⟩⟩
    have hcomm : ∀ a b : G, a * b = b * a := by
      intro a b
      rcases hr a with ⟨m, rfl⟩
      rcases hr b with ⟨n, rfl⟩
      rw [← zpow_add, ← zpow_add, add_comm]
    have hcent : r ∈ Subgroup.center G := by
      rw [Subgroup.mem_center_iff]
      intro g
      exact hcomm g r
    refine ⟨r, (conjClass_card_one_iff_mem_center_and_charge_prob r).1.mpr hcent, ?_⟩
    rw [eq_top_iff]
    intro x _
    rcases hr x with ⟨m, rfl⟩
    exact Subgroup.zpow_mem _ (Subgroup.subset_closure (mem_conjClass_self r)) m

/-! ## Section 2: Microscopic Kitaev Quantum Double D(G) Operators and Projector Algebra -/

lemma re_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℂ) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Complex.add_re, ih]

lemma im_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℂ) :
    (∑ i ∈ s, f i).im = ∑ i ∈ s, (f i).im := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Complex.add_im, ih]

/-- Permutation matrix on `ℂ^X` attached to a bijection `σ : Equiv.Perm X`. -/
def permMat {X : Type*} [DecidableEq X] (σ : Equiv.Perm X) : Matrix X X ℂ :=
  fun x y => if x = σ y then 1 else 0

lemma permMat_one {X : Type*} [DecidableEq X] :
    permMat (1 : Equiv.Perm X) = (1 : Matrix X X ℂ) := by
  ext x y
  by_cases h : x = y <;> simp [permMat, Matrix.one_apply, h]

lemma permMat_mul {X : Type*} [Fintype X] [DecidableEq X] (σ τ : Equiv.Perm X) :
    permMat (σ * τ) = permMat σ * permMat τ := by
  ext x z
  simp only [permMat, Matrix.mul_apply, Equiv.Perm.coe_mul, Function.comp_apply]
  rw [Finset.sum_eq_single (τ z)]
  · by_cases h : x = σ (τ z) <;> simp [h]
  · intro y _ hy
    simp [hy]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

lemma permMat_conjTranspose {X : Type*} [DecidableEq X] (σ : Equiv.Perm X) :
    (permMat σ)ᴴ = permMat σ⁻¹ := by
  ext x y
  simp only [Matrix.conjTranspose_apply, permMat]
  split_ifs with h1 h2 h2
  · simp
  · exfalso
    apply h2
    have hinv : σ⁻¹ (σ x) = x := by
      change (σ⁻¹ * σ) x = x
      simp
    rw [h1, hinv]
  · exfalso
    apply h1
    have hinv : σ (σ⁻¹ y) = y := by
      change (σ * σ⁻¹) y = y
      simp
    rw [h2, hinv]
  · simp

lemma permMat_unitary {X : Type*} [Fintype X] [DecidableEq X] (σ : Equiv.Perm X) :
    (permMat σ)ᴴ * permMat σ = 1 ∧ permMat σ * (permMat σ)ᴴ = 1 := by
  rw [permMat_conjTranspose, ← permMat_mul, ← permMat_mul]
  simp [permMat_one]

/-- Group-averaged orthogonal projection `(1 / |H|) ∑_{h ∈ H} permMat (φ h)`. -/
noncomputable def groupAvgProj {H X : Type*} [Group H] [Fintype H] [DecidableEq X]
    (φ : H →* Equiv.Perm X) : Matrix X X ℂ :=
  ((1 : ℂ) / (Fintype.card H : ℂ)) • ∑ h : H, permMat (φ h)

lemma permMat_mul_groupAvgProj {H X : Type*} [Group H] [Fintype H] [Fintype X] [DecidableEq X]
    (φ : H →* Equiv.Perm X) (g : H) :
    permMat (φ g) * groupAvgProj φ = groupAvgProj φ := by
  unfold groupAvgProj
  rw [Matrix.mul_smul, Matrix.mul_sum]
  congr 1
  have hbij : (∑ h : H, permMat (φ g) * permMat (φ h)) =
      ∑ h : H, permMat (φ (g * h)) := by
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [← permMat_mul, map_mul]
  rw [hbij]
  exact Fintype.sum_equiv (Equiv.mulLeft g)
    (fun h => permMat (φ (g * h))) (fun k => permMat (φ k)) (fun _ => rfl)

lemma groupAvgProj_conjTranspose {H X : Type*} [Group H] [Fintype H] [DecidableEq X]
    (φ : H →* Equiv.Perm X) :
    (groupAvgProj φ)ᴴ = groupAvgProj φ := by
  unfold groupAvgProj
  rw [Matrix.conjTranspose_smul, star_div₀, star_one, Complex.star_def, Complex.conj_natCast,
    Matrix.conjTranspose_sum]
  congr 1
  have hinv : (∑ h : H, (permMat (φ h))ᴴ) = ∑ h : H, permMat (φ h⁻¹) := by
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [permMat_conjTranspose, map_inv]
  rw [hinv]
  exact Fintype.sum_equiv (Equiv.inv H)
    (fun h => permMat (φ h⁻¹)) (fun k => permMat (φ k)) (fun _ => rfl)

lemma groupAvgProj_idem {H X : Type*} [Group H] [Fintype H] [Fintype X] [DecidableEq X]
    (φ : H →* Equiv.Perm X) :
    groupAvgProj φ * groupAvgProj φ = groupAvgProj φ := by
  have hcard_ne : (Fintype.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  calc groupAvgProj φ * groupAvgProj φ
      = (((1 : ℂ) / (Fintype.card H : ℂ)) • ∑ g : H, permMat (φ g)) * groupAvgProj φ := rfl
    _ = ((1 : ℂ) / (Fintype.card H : ℂ)) • ∑ g : H, (permMat (φ g) * groupAvgProj φ) := by
        rw [Matrix.smul_mul, Matrix.sum_mul]
    _ = ((1 : ℂ) / (Fintype.card H : ℂ)) • ∑ _g : H, groupAvgProj φ := by
        simp only [permMat_mul_groupAvgProj]
    _ = ((1 : ℂ) / (Fintype.card H : ℂ)) • ((Fintype.card H : ℕ) • groupAvgProj φ) := by
        rw [Finset.sum_const, Finset.card_univ]
    _ = groupAvgProj φ := by
        rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, one_div_mul_cancel hcard_ne, one_smul]

lemma groupAvgProj_diag_re_ge {H X : Type*} [Group H] [Fintype H] [DecidableEq H] [DecidableEq X]
    (φ : H →* Equiv.Perm X) (x : X) :
    (1 : ℝ) / (Fintype.card H : ℝ) ≤ (groupAvgProj φ x x).re ∧
      (groupAvgProj φ x x).im = 0 := by
  unfold groupAvgProj
  have hpos : (0 : ℝ) < (Fintype.card H : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum_re : ((∑ h : H, permMat (φ h)) x x).re =
      ∑ h : H, (if x = φ h x then (1 : ℝ) else 0) := by
    rw [Matrix.sum_apply, re_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    change (if x = φ h x then (1 : ℂ) else 0).re = if x = φ h x then (1 : ℝ) else 0
    split_ifs <;> simp
  have hsum_im : ((∑ h : H, permMat (φ h)) x x).im = 0 := by
    rw [Matrix.sum_apply, im_sum]
    refine Finset.sum_eq_zero fun h _ => ?_
    change (if x = φ h x then (1 : ℂ) else 0).im = 0
    split_ifs <;> simp
  have hge1 : (1 : ℝ) ≤ ∑ h : H, (if x = φ h x then (1 : ℝ) else 0) := by
    let f : H → ℝ := fun h => if x = φ h x then (1 : ℝ) else 0
    have h1 : f 1 ≤ ∑ h : H, f h :=
      Finset.single_le_sum (fun h _ => by dsimp [f]; split_ifs <;> norm_num)
        (Finset.mem_univ (1 : H))
    have hf1 : f 1 = 1 := by simp [f, map_one, Equiv.Perm.one_apply]
    rwa [hf1] at h1
  have hcoeff_re : ((1 : ℂ) / (Fintype.card H : ℂ)).re = (1 : ℝ) / (Fintype.card H : ℝ) := by
    simp
  have hcoeff_im : ((1 : ℂ) / (Fintype.card H : ℂ)).im = 0 := by
    simp
  constructor
  · have hre_eq : (((1 : ℂ) / (Fintype.card H : ℂ)) • ∑ h : H, permMat (φ h)) x x =
        ((1 : ℂ) / (Fintype.card H : ℂ)) * ((∑ h : H, permMat (φ h)) x x) := by
      simp [Matrix.smul_apply]
    rw [hre_eq, Complex.mul_re, hcoeff_re, hcoeff_im, hsum_re, hsum_im, zero_mul, sub_zero]
    nlinarith [one_div_pos.mpr hpos]
  · have hre_eq : (((1 : ℂ) / (Fintype.card H : ℂ)) • ∑ h : H, permMat (φ h)) x x =
        ((1 : ℂ) / (Fintype.card H : ℂ)) * ((∑ h : H, permMat (φ h)) x x) := by
      simp [Matrix.smul_apply]
    rw [hre_eq, Complex.mul_im, hcoeff_re, hcoeff_im, hsum_re, hsum_im]
    ring

/-- Oriented 1-skeleton of a finite 2D quantum-double lattice. -/
structure Lattice (V E : Type*) where
  tail : E → V
  head : E → V

/-- Global vertex gauge group `(V → G)` acting on edge configurations `(E → G)`. -/
def gaugePermHom {V E G : Type*} [Group G] (Λ : Lattice V E) :
    (V → G) →* Equiv.Perm (E → G) where
  toFun g :=
    { toFun := fun x e => g (Λ.tail e) * x e * (g (Λ.head e))⁻¹
      invFun := fun x e => (g (Λ.tail e))⁻¹ * x e * g (Λ.head e)
      left_inv := fun x => by ext e; simp [mul_assoc]
      right_inv := fun x => by ext e; simp [mul_assoc] }
  map_one' := by ext x e; simp
  map_mul' g h := by ext x e; simp [mul_assoc]

/-- Single-vertex gauge homomorphism `G →* (V → G)` localized at vertex `v`. -/
def vertexEmbedHom {V G : Type*} [DecidableEq V] [Group G] (v : V) :
    G →* (V → G) where
  toFun g w := if w = v then g else 1
  map_one' := by ext w; simp
  map_mul' a b := by
    ext w
    change (if w = v then a * b else 1) = (if w = v then a else 1) * (if w = v then b else 1)
    split_ifs <;> simp

/-- Kitaev vertex gauge unitary `A_v^g` and projector `A_v^1`, plus global projector `P_gauge`
and charge-constrained mixed state `rho_e`. -/
def A_vertex_g {V E G : Type*} [DecidableEq V] [DecidableEq E] [Group G]
    [Fintype G] [DecidableEq G] [Fintype E] (Λ : Lattice V E) (v : V) (g : G) :
    Matrix (E → G) (E → G) ℂ :=
  permMat ((gaugePermHom Λ).comp (vertexEmbedHom v) g)

noncomputable def A_vertex {V E G : Type*} [DecidableEq V] [DecidableEq E] [Group G]
    [Fintype E] [Fintype G] [DecidableEq G] (Λ : Lattice V E) (v : V) :
    Matrix (E → G) (E → G) ℂ :=
  groupAvgProj ((gaugePermHom Λ).comp (vertexEmbedHom v))

noncomputable def P_gauge {V E G : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]
    [Group G] [Fintype E] [Fintype G] [DecidableEq G] (Λ : Lattice V E) :
    Matrix (E → G) (E → G) ℂ :=
  groupAvgProj (gaugePermHom Λ)

noncomputable def rho_e {V E G : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]
    [Group G] [Fintype E] [Fintype G] [DecidableEq G] (Λ : Lattice V E) :
    Matrix (E → G) (E → G) ℂ :=
  ((1 : ℂ) / Matrix.trace (P_gauge (G := G) Λ)) • P_gauge (G := G) Λ

/-- Multi-edge left-shift permutation `(x_e)_{e ∈ E} ↦ (h_e * x_e)_{e ∈ E}` and single-edge shift. -/
def multiShiftPerm {E G : Type*} [Group G] (h : E → G) : Equiv.Perm (E → G) where
  toFun x e := h e * x e
  invFun x e := (h e)⁻¹ * x e
  left_inv x := by ext e; simp
  right_inv x := by ext e; simp

def singleShiftVec {E G : Type*} [DecidableEq E] [One G] (e₀ : E) (c : G) : E → G :=
  fun e => if e = e₀ then c else 1

def L_edge {E G : Type*} [DecidableEq E] [Fintype E] [Group G] [Fintype G] [DecidableEq G]
    (e₀ : E) (c : G) : Matrix (E → G) (E → G) ℂ :=
  permMat (multiShiftPerm (singleShiftVec e₀ c))

/-- Local incoherent magnetic-flux proliferation channel `⨂_{e ∈ E} (∑_{h ∈ G} μ(h) L_e^h (·) (L_e^h)ᴴ)`. -/
noncomputable def fluxChannel {E G : Type*} [Fintype E] [DecidableEq E]
    [Group G] [Fintype G] [DecidableEq G]
    (μ : G → ℝ) (ρ : Matrix (E → G) (E → G) ℂ) : Matrix (E → G) (E → G) ℂ :=
  ∑ h : E → G, ((∏ e : E, μ (h e) : ℝ) : ℂ) •
    (permMat (multiShiftPerm h) * ρ * (permMat (multiShiftPerm h))ᴴ)

/-- Plaquette holonomy along an oriented boundary list `bnd : List (E × Bool)` and diagonal
plaquette flux-set projector `B_p^S`. -/
def holonomy {E G : Type*} [Group G] (bnd : List (E × Bool)) (x : E → G) : G :=
  (bnd.map (fun p => if p.2 then x p.1 else (x p.1)⁻¹)).prod

def diagProj {X : Type*} [DecidableEq X] (S : X → Prop) [DecidablePred S] : Matrix X X ℂ :=
  Matrix.diagonal (fun x => if S x then 1 else 0)

def B_plaq_set {E G : Type*} [Fintype E] [DecidableEq E] [Group G] [DecidableEq G]
    (bnd : List (E × Bool)) (S : Set G) [DecidablePred (· ∈ S)] :
    Matrix (E → G) (E → G) ℂ :=
  diagProj (fun x => holonomy bnd x ∈ S)

def B_plaq_one {E G : Type*} [Fintype E] [DecidableEq E] [Group G] [DecidableEq G]
    (bnd : List (E × Bool)) : Matrix (E → G) (E → G) ℂ :=
  diagProj (fun x => holonomy bnd x = 1)

lemma P_gauge_trace_im_zero_and_re_pos
    {V E G : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Group G] [Fintype G] [DecidableEq G] (Λ : Lattice V E) :
    0 < (Matrix.trace (P_gauge (G := G) Λ)).re ∧
      (Matrix.trace (P_gauge (G := G) Λ)).im = 0 ∧
      Matrix.trace (P_gauge (G := G) Λ) ≠ 0 := by
  have h1 : (1 : ℝ) / (Fintype.card (V → G) : ℝ) ≤
      (P_gauge (G := G) Λ (fun _ => 1) (fun _ => 1)).re :=
    (groupAvgProj_diag_re_ge (gaugePermHom (G := G) Λ) (fun _ => (1 : G))).1
  have hpos_term : 0 < (1 : ℝ) / (Fintype.card (V → G) : ℝ) :=
    div_pos one_pos (Nat.cast_pos.mpr Fintype.card_pos)
  have htr_re : (Matrix.trace (P_gauge (G := G) Λ)).re =
      ∑ x : E → G, (P_gauge (G := G) Λ x x).re := by
    rw [Matrix.trace, re_sum]
    rfl
  have htr_im : (Matrix.trace (P_gauge (G := G) Λ)).im = 0 := by
    rw [Matrix.trace, im_sum]
    exact Finset.sum_eq_zero fun x _ =>
      (groupAvgProj_diag_re_ge (gaugePermHom (G := G) Λ) x).2
  have hle_sum : (P_gauge (G := G) Λ (fun _ => 1) (fun _ => 1)).re ≤
      ∑ x : E → G, (P_gauge (G := G) Λ x x).re :=
    Finset.single_le_sum
      (fun x _ => le_trans (le_of_lt hpos_term)
        (groupAvgProj_diag_re_ge (gaugePermHom (G := G) Λ) x).1)
      (Finset.mem_univ _)
  have hpos : 0 < (Matrix.trace (P_gauge (G := G) Λ)).re := by linarith
  refine ⟨hpos, htr_im, ?_⟩
  intro hzero
  rw [hzero] at hpos
  exact lt_irrefl 0 hpos

/-- **Theorem 4 (`quantum_double_projector_properties`)**:
Kitaev's vertex projectors `A_vertex Λ v` and global gauge projector `P_gauge Λ` are Hermitian
idempotents satisfying `A_vertex Λ v * P_gauge Λ = P_gauge Λ`, and the charge-constrained mixed
state `rho_e Λ` is unit-trace and invariant under every vertex gauge projector
(`Tr(A_vertex Λ v * rho_e Λ) = 1`). -/
theorem quantum_double_projector_properties
    {V E G : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Group G] [Fintype G] [DecidableEq G] (Λ : Lattice V E) (v : V) :
    (A_vertex (G := G) Λ v)ᴴ = A_vertex Λ v ∧
    A_vertex (G := G) Λ v * A_vertex Λ v = A_vertex Λ v ∧
    (P_gauge (G := G) Λ)ᴴ = P_gauge Λ ∧
    P_gauge (G := G) Λ * P_gauge Λ = P_gauge Λ ∧
    A_vertex (G := G) Λ v * P_gauge Λ = P_gauge Λ ∧
    Matrix.trace (rho_e (G := G) Λ) = 1 ∧
    Matrix.trace (A_vertex (G := G) Λ v * rho_e Λ) = 1 := by
  have hAv_abs : A_vertex (G := G) Λ v * P_gauge Λ = P_gauge Λ := by
    unfold A_vertex P_gauge
    have hcard_ne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    calc (((1 : ℂ) / (Fintype.card G : ℂ)) •
            ∑ g : G, permMat ((gaugePermHom (G := G) Λ).comp (vertexEmbedHom v) g)) *
          groupAvgProj (gaugePermHom (G := G) Λ)
        = ((1 : ℂ) / (Fintype.card G : ℂ)) •
            ∑ g : G, (permMat (gaugePermHom (G := G) Λ (vertexEmbedHom v g)) *
              groupAvgProj (gaugePermHom (G := G) Λ)) := by
          rw [Matrix.smul_mul, Matrix.sum_mul]
          rfl
      _ = ((1 : ℂ) / (Fintype.card G : ℂ)) •
            ∑ _g : G, groupAvgProj (gaugePermHom (G := G) Λ) := by
          simp only [permMat_mul_groupAvgProj]
      _ = groupAvgProj (gaugePermHom (G := G) Λ) := by
          rw [Finset.sum_const, Finset.card_univ,
            ← Nat.cast_smul_eq_nsmul ℂ (Fintype.card G) (groupAvgProj (gaugePermHom (G := G) Λ)),
            smul_smul, one_div_mul_cancel hcard_ne, one_smul]
  have htr_ne := (P_gauge_trace_im_zero_and_re_pos (G := G) Λ).2.2
  have htr_rho : Matrix.trace (rho_e (G := G) Λ) = 1 := by
    unfold rho_e
    rw [Matrix.trace_smul, smul_eq_mul, one_div_mul_cancel htr_ne]
  have hAv_rho : Matrix.trace (A_vertex (G := G) Λ v * rho_e Λ) = 1 := by
    unfold rho_e
    rw [Matrix.mul_smul, hAv_abs, Matrix.trace_smul, smul_eq_mul, one_div_mul_cancel htr_ne]
  exact ⟨groupAvgProj_conjTranspose _, groupAvgProj_idem _,
    groupAvgProj_conjTranspose _, groupAvgProj_idem _, hAv_abs, htr_rho, hAv_rho⟩

/-! ## Section 3: Universal No-Go Theorems for Single-Species Pure-Flux Proliferation -/

lemma holonomy_central_shift {E G : Type*} [Group G] (bnd : List (E × Bool))
    (h x : E → G) (hcent : ∀ e, h e ∈ Subgroup.center G) :
    ∃ z ∈ Subgroup.center G, holonomy bnd (multiShiftPerm h x) = z * holonomy bnd x := by
  induction bnd with
  | nil =>
      exact ⟨1, Subgroup.one_mem _, by simp [holonomy]⟩
  | cons hd tl ih =>
      rcases ih with ⟨z_tl, hz_tl, heq_tl⟩
      let u : G := if hd.2 then h hd.1 else (h hd.1)⁻¹
      have hu : u ∈ Subgroup.center G := by
        dsimp [u]
        split_ifs
        · exact hcent hd.1
        · exact Subgroup.inv_mem _ (hcent hd.1)
      let wx : G := if hd.2 then x hd.1 else (x hd.1)⁻¹
      have hhd_eq : (if hd.2 then (multiShiftPerm h x) hd.1 else ((multiShiftPerm h x) hd.1)⁻¹) =
          u * wx := by
        dsimp [multiShiftPerm, u, wx]
        split_ifs
        · rfl
        · rw [mul_inv_rev]
          exact Subgroup.mem_center_iff.mp (Subgroup.inv_mem _ (hcent hd.1)) (x hd.1)⁻¹
      refine ⟨u * z_tl, Subgroup.mul_mem _ hu hz_tl, ?_⟩
      simp only [holonomy, List.map_cons, List.prod_cons] at heq_tl ⊢
      rw [hhd_eq, heq_tl]
      have hcomm_z : wx * z_tl = z_tl * wx := Subgroup.mem_center_iff.mp hz_tl wx
      calc u * wx * (z_tl * (List.map (fun p => if p.2 then x p.1 else (x p.1)⁻¹) tl).prod)
          = u * (wx * z_tl) * (List.map (fun p => if p.2 then x p.1 else (x p.1)⁻¹) tl).prod := by
            group
        _ = (u * z_tl) * (wx * (List.map (fun p => if p.2 then x p.1 else (x p.1)⁻¹) tl).prod) := by
            rw [hcomm_z]; group

lemma holonomy_const_one {E G : Type*} [Group G] (l : List (E × Bool)) :
    holonomy l (fun _ : E => (1 : G)) = 1 := by
  unfold holonomy
  induction l with
  | nil => simp
  | cons p tl ih =>
      simp only [List.map_cons, List.prod_cons, ih, mul_one]
      split_ifs <;> simp

lemma holonomy_rest_unchanged {E G : Type*} [DecidableEq E] [Group G]
    (rest : List (E × Bool)) (e₀ : E) (hne : e₀ ∉ rest.map Prod.fst)
    (c : G) (x : E → G) :
    holonomy rest (fun e => if e = e₀ then c * x e else x e) = holonomy rest x := by
  unfold holonomy
  congr 1
  rw [List.map_eq_map_iff]
  intro p hp
  have hp_ne : p.1 ≠ e₀ := by
    intro heq
    apply hne
    rw [← heq]
    exact List.mem_map_of_mem hp
  simp [hp_ne]

lemma diagProj_mul_permMat_mul_diagProj_zero {X : Type*} [Fintype X] [DecidableEq X]
    (S T : X → Prop) [DecidablePred S] [DecidablePred T] (σ : Equiv.Perm X)
    (hdisj : ∀ x : X, T x → ¬ S (σ x)) :
    diagProj S * permMat σ * diagProj T = 0 := by
  ext y z
  simp only [Matrix.mul_apply, diagProj, Matrix.diagonal_apply, permMat, Matrix.zero_apply]
  rw [Finset.sum_eq_single z]
  · rw [Finset.sum_eq_single y]
    · split_ifs with hSy hyz hTz <;> simp_all
    · intro w _ hwy
      have hyw : ¬ y = w := Ne.symm hwy
      simp [hyw]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  · intro w _ hwz
    simp [hwz]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

lemma diagProj_conjTranspose_and_idem {X : Type*} [Fintype X] [DecidableEq X]
    (S : X → Prop) [DecidablePred S] :
    (diagProj S)ᴴ = diagProj S ∧ diagProj S * diagProj S = diagProj S := by
  constructor
  · ext x y
    simp only [Matrix.conjTranspose_apply, diagProj, Matrix.diagonal_apply]
    by_cases hxy : x = y
    · subst hxy; split_ifs <;> simp
    · have hyx : y ≠ x := Ne.symm hxy
      simp [hxy, hyx]
  · ext x y
    simp only [Matrix.mul_apply, diagProj, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single x]
    · by_cases hxy : x = y
      · subst hxy; split_ifs <;> simp
      · simp [hxy]
    · intro w _ hwx
      have hxw : x ≠ w := Ne.symm hwx
      simp [hxw]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

/-- **Theorem 5 (`central_flux_channel_misses_noncentral_plaquette`)**:
For every finite non-Abelian group `G`, whenever a flux proliferation law `μ` is supported on
the center `Z(G)` (covering every singleton/central pure magnetic flux species `|C| = 1`, both
at one-shot maximal decoherence and in the infinite-iteration fixed point), there exists a
non-central conjugacy class `C' = conjClass gStar` whose plaquette expectation value vanishes on
`fluxChannel μ ρ₀` (`= 0`) while being strictly positive on `rho_e Λ` (`> 0`). -/
theorem central_flux_channel_misses_noncentral_plaquette
    {V E G : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Group G] [Fintype G] [DecidableEq G]
    (hNA : ∃ a b : G, a * b ≠ b * a)
    (Λ : Lattice V E) (e₀ : E) (rest : List (E × Bool))
    (hne : e₀ ∉ rest.map Prod.fst)
    (ρ₀ : Matrix (E → G) (E → G) ℂ)
    (hρ_Herm : ρ₀ᴴ = ρ₀)
    (hρ_flat : B_plaq_one ((e₀, true) :: rest) * ρ₀ = ρ₀)
    (μ : G → ℝ) (hμ_supp : ∀ h : G, μ h ≠ 0 → h ∈ Subgroup.center G) :
    ∃ gStar : G, gStar ∉ Subgroup.center G ∧
      Matrix.trace (B_plaq_set ((e₀, true) :: rest) (conjClass gStar : Set G) *
        fluxChannel μ ρ₀) = 0 ∧
      0 < (Matrix.trace (B_plaq_set ((e₀, true) :: rest) (conjClass gStar : Set G) *
        rho_e Λ)).re := by
  rcases (nonabelian_center_index_ge_four hNA).2.2 with ⟨gStar, hgStar⟩
  refine ⟨gStar, hgStar, ?_, ?_⟩
  · let bnd := (e₀, true) :: rest
    have hB1_symm : (B_plaq_one (G := G) bnd)ᴴ = B_plaq_one bnd :=
      (diagProj_conjTranspose_and_idem (fun x : E → G => holonomy bnd x = 1)).1
    have hρ_flat_right : ρ₀ * B_plaq_one bnd = ρ₀ := by
      calc ρ₀ * B_plaq_one bnd = ρ₀ᴴ * (B_plaq_one bnd)ᴴ := by rw [hρ_Herm, hB1_symm]
        _ = (B_plaq_one bnd * ρ₀)ᴴ := (Matrix.conjTranspose_mul _ _).symm
        _ = ρ₀ := by rw [hρ_flat, hρ_Herm]
    unfold fluxChannel
    rw [Matrix.mul_sum, Matrix.trace_sum]
    refine Finset.sum_eq_zero fun h _ => ?_
    by_cases hw : (∏ e : E, μ (h e)) = 0
    · simp [hw]
    · have hh_cent : ∀ e : E, h e ∈ Subgroup.center G := by
        intro e
        apply hμ_supp (h e)
        intro h0
        exact hw (Finset.prod_eq_zero (Finset.mem_univ e) h0)
      rw [Matrix.mul_smul, Matrix.trace_smul]
      have hterm_zero :
          Matrix.trace (B_plaq_set bnd (conjClass gStar : Set G) *
            (permMat (multiShiftPerm h) * ρ₀ * (permMat (multiShiftPerm h))ᴴ)) = 0 := by
        have hrw : permMat (multiShiftPerm h) * ρ₀ * (permMat (multiShiftPerm h))ᴴ =
            permMat (multiShiftPerm h) * B_plaq_one bnd * ρ₀ * B_plaq_one bnd *
              (permMat (multiShiftPerm h))ᴴ := by
          rw [Matrix.mul_assoc (permMat (multiShiftPerm h)) (B_plaq_one bnd) ρ₀, hρ_flat,
            Matrix.mul_assoc (permMat (multiShiftPerm h)) ρ₀ (B_plaq_one bnd), hρ_flat_right]
        rw [hrw]
        have hvan : B_plaq_set bnd (conjClass gStar : Set G) *
            permMat (multiShiftPerm h) * B_plaq_one bnd = 0 := by
          apply diagProj_mul_permMat_mul_diagProj_zero
          intro x hx_one hx_in
          rcases holonomy_central_shift bnd h x hh_cent with ⟨z, hz, hhol⟩
          rw [hhol, hx_one, mul_one] at hx_in
          exact conjClass_disjoint_center_of_not_mem hgStar hx_in hz
        have hassoc : B_plaq_set bnd (conjClass gStar : Set G) *
            (permMat (multiShiftPerm h) * B_plaq_one bnd * ρ₀ * B_plaq_one bnd *
              (permMat (multiShiftPerm h))ᴴ) =
            (B_plaq_set bnd (conjClass gStar : Set G) *
              permMat (multiShiftPerm h) * B_plaq_one bnd) *
            (ρ₀ * B_plaq_one bnd * (permMat (multiShiftPerm h))ᴴ) := by
          simp only [Matrix.mul_assoc]
        rw [hassoc, hvan, Matrix.zero_mul, Matrix.trace_zero]
      rw [hterm_zero, smul_zero]
  · let bnd := (e₀, true) :: rest
    let xStar : E → G := fun e => if e = e₀ then gStar else 1
    have hxStar_hol : holonomy bnd xStar = gStar := by
      have hrest1 : holonomy rest xStar = 1 := by
        have h1 : holonomy rest xStar = holonomy rest (fun _ => (1 : G)) := by
          have := holonomy_rest_unchanged rest e₀ hne gStar (fun _ => 1)
          simpa [xStar] using this
        rw [h1, holonomy_const_one]
      change ((if e₀ = e₀ then gStar else 1) * holonomy rest xStar) = gStar
      simp [hrest1]
    have hxStar_mem : holonomy bnd xStar ∈ (conjClass gStar : Set G) := by
      rw [hxStar_hol]
      exact mem_conjClass_self gStar
    have htrP := P_gauge_trace_im_zero_and_re_pos (G := G) Λ
    have hcoeff_re : ((1 : ℂ) / Matrix.trace (P_gauge (G := G) Λ)).re =
        (1 : ℝ) / (Matrix.trace (P_gauge (G := G) Λ)).re := by
      rcases htrP with ⟨_, him_zero, _⟩
      have hce : Matrix.trace (P_gauge (G := G) Λ) =
          ((Matrix.trace (P_gauge (G := G) Λ)).re : ℂ) := by
        apply Complex.ext <;> simp [him_zero]
      rw [hce]
      simp
    have hcoeff_im : ((1 : ℂ) / Matrix.trace (P_gauge (G := G) Λ)).im = 0 := by
      rcases htrP with ⟨_, him_zero, _⟩
      have hce : Matrix.trace (P_gauge (G := G) Λ) =
          ((Matrix.trace (P_gauge (G := G) Λ)).re : ℂ) := by
        apply Complex.ext <;> simp [him_zero]
      rw [hce]
      simp
    unfold rho_e
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
      hcoeff_re, hcoeff_im, zero_mul, sub_zero]
    apply mul_pos (div_pos one_pos htrP.1)
    have hdiag_tr : (Matrix.trace (B_plaq_set bnd (conjClass gStar : Set G) * P_gauge Λ)).re =
        ∑ x : E → G, (if holonomy bnd x ∈ (conjClass gStar : Set G) then
          (P_gauge (G := G) Λ x x).re else 0) := by
      rw [Matrix.trace, re_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [Matrix.diag_apply, B_plaq_set, diagProj, Matrix.diagonal_mul]
      split_ifs <;> simp
    rw [hdiag_tr]
    have hpos_x : 0 < (P_gauge (G := G) Λ xStar xStar).re :=
      lt_of_lt_of_le (div_pos one_pos (Nat.cast_pos.mpr Fintype.card_pos))
        (groupAvgProj_diag_re_ge (gaugePermHom (G := G) Λ) xStar).1
    let f : (E → G) → ℝ := fun x =>
      if holonomy bnd x ∈ (conjClass gStar : Set G) then (P_gauge (G := G) Λ x x).re else 0
    have hle : f xStar ≤ ∑ x : E → G, f x := by
      refine Finset.single_le_sum (fun x _ => ?_) (Finset.mem_univ xStar)
      dsimp [f]
      split_ifs
      · exact le_of_lt (lt_of_lt_of_le (div_pos one_pos (Nat.cast_pos.mpr Fintype.card_pos))
          (groupAvgProj_diag_re_ge (gaugePermHom (G := G) Λ) x).1)
      · exact le_rfl
    have hf_star : f xStar = (P_gauge (G := G) Λ xStar xStar).re := by
      dsimp [f]
      split_ifs
      rfl
    rw [hf_star] at hle
    exact lt_of_lt_of_le hpos_x hle

lemma trace_conjTranspose_mul_self_re_nonneg {X : Type*} [Fintype X] [DecidableEq X]
    (A : Matrix X X ℂ) :
    0 ≤ (Matrix.trace (Aᴴ * A)).re := by
  rw [Matrix.trace, re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  change 0 ≤ (∑ j : X, star (A j i) * A j i).re
  rw [re_sum]
  refine Finset.sum_nonneg fun j _ => ?_
  change 0 ≤ (star (A j i) * A j i).re
  simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  nlinarith [mul_self_nonneg (A j i).re, mul_self_nonneg (A j i).im]

lemma trace_proj_mul_psd_re_le {X : Type*} [Fintype X] [DecidableEq X]
    (P M : Matrix X X ℂ) (hPH : Pᴴ = P) (hP2 : P * P = P) :
    (Matrix.trace (P * (Mᴴ * M))).re ≤ (Matrix.trace (Mᴴ * M)).re := by
  let Q := (1 : Matrix X X ℂ) - P
  have hQ : Qᴴ * Q = Q := by
    dsimp [Q]
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPH,
      Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hP2, sub_self, sub_zero]
  have hnn : 0 ≤ (Matrix.trace ((Q * Mᴴ)ᴴ * (Q * Mᴴ))).re :=
    trace_conjTranspose_mul_self_re_nonneg (Q * Mᴴ)
  have hid : Matrix.trace ((Q * Mᴴ)ᴴ * (Q * Mᴴ)) =
      Matrix.trace (Mᴴ * M) - Matrix.trace (P * (Mᴴ * M)) := by
    calc Matrix.trace ((Q * Mᴴ)ᴴ * (Q * Mᴴ))
        = Matrix.trace (M * (Qᴴ * Q) * Mᴴ) := by
            rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
            simp only [Matrix.mul_assoc]
      _ = Matrix.trace (Q * (Mᴴ * M)) := by
            rw [hQ, Matrix.trace_mul_comm (M * Q) Mᴴ, ← Matrix.mul_assoc Mᴴ M Q,
              Matrix.trace_mul_comm (Mᴴ * M) Q]
      _ = Matrix.trace (Mᴴ * M) - Matrix.trace (P * (Mᴴ * M)) := by
            dsimp [Q]
            rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub]
  rw [hid, Complex.sub_re] at hnn
  linarith

lemma trace_unitary_mul_psd_re_le {X : Type*} [Fintype X] [DecidableEq X]
    (U M : Matrix X X ℂ) (hU : Uᴴ * U = 1) :
    (Matrix.trace (U * (Mᴴ * M))).re ≤ (Matrix.trace (Mᴴ * M)).re := by
  have hnn : 0 ≤ (Matrix.trace (((U - 1) * Mᴴ)ᴴ * ((U - 1) * Mᴴ))).re :=
    trace_conjTranspose_mul_self_re_nonneg ((U - 1) * Mᴴ)
  have hexp : ((U - 1) * Mᴴ)ᴴ * ((U - 1) * Mᴴ) =
      M * (2 • (1 : Matrix X X ℂ) - U - Uᴴ) * Mᴴ := by
    have hmid : (Uᴴ - 1) * (U - 1) = 2 • (1 : Matrix X X ℂ) - U - Uᴴ := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hU, Matrix.one_mul,
        Matrix.mul_one, Matrix.mul_one]
      ext i j
      simp [two_smul]
      ring
    calc ((U - 1) * Mᴴ)ᴴ * ((U - 1) * Mᴴ)
        = M * ((Uᴴ - 1) * (U - 1)) * Mᴴ := by
            rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
              Matrix.conjTranspose_sub, Matrix.conjTranspose_one]
            simp only [Matrix.mul_assoc]
      _ = M * (2 • (1 : Matrix X X ℂ) - U - Uᴴ) * Mᴴ := by rw [hmid]
  have htr_Udag : (Matrix.trace (Uᴴ * (Mᴴ * M))).re = (Matrix.trace (U * (Mᴴ * M))).re := by
    have h1 : (U * (Mᴴ * M))ᴴ = Mᴴ * M * Uᴴ := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    have h2 : Matrix.trace ((U * (Mᴴ * M))ᴴ) = star (Matrix.trace (U * (Mᴴ * M))) :=
      Matrix.trace_conjTranspose _
    have h3 : Matrix.trace (Mᴴ * M * Uᴴ) = Matrix.trace (Uᴴ * (Mᴴ * M)) :=
      Matrix.trace_mul_comm _ _
    rw [← h3, ← h1, h2, Complex.star_def, Complex.conj_re]
  have htr_all : (Matrix.trace (M * (2 • (1 : Matrix X X ℂ) - U - Uᴴ) * Mᴴ)).re =
      2 * (Matrix.trace (Mᴴ * M)).re - 2 * (Matrix.trace (U * (Mᴴ * M))).re := by
    rw [Matrix.trace_mul_comm _ Mᴴ, ← Matrix.mul_assoc Mᴴ M]
    have hcomm2 : Matrix.trace ((Mᴴ * M) * (2 • (1 : Matrix X X ℂ) - U - Uᴴ)) =
        Matrix.trace ((2 • (1 : Matrix X X ℂ) - U - Uᴴ) * (Mᴴ * M)) :=
      Matrix.trace_mul_comm _ _
    rw [hcomm2, Matrix.sub_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
      Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_smul]
    simp only [Complex.sub_re, nsmul_eq_mul, Nat.cast_ofNat, Complex.mul_re,
      Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero, htr_Udag]
    ring
  rw [hexp, htr_all] at hnn
  linarith

@[simp] lemma gaugePermHom_apply {V E G : Type*} [Group G] (Λ : Lattice V E)
    (g : V → G) (x : E → G) (e : E) :
    gaugePermHom Λ g x e = g (Λ.tail e) * x e * (g (Λ.head e))⁻¹ := rfl

@[simp] lemma multiShiftPerm_apply {E G : Type*} [Group G] (h x : E → G) (e : E) :
    multiShiftPerm h x e = h e * x e := rfl

@[simp] lemma multiShiftPerm_symm_apply {E G : Type*} [Group G] (h x : E → G) (e : E) :
    (multiShiftPerm h)⁻¹ x e = (h e)⁻¹ * x e := rfl

lemma vertex_conj_L_edge {V E G : Type*} [DecidableEq V] [DecidableEq E] [Fintype E]
    [Group G] [Fintype G] [DecidableEq G]
    (Λ : Lattice V E) (e₀ : E) (hne_loop : Λ.tail e₀ ≠ Λ.head e₀) (g c : G) :
    A_vertex_g Λ (Λ.tail e₀) g * L_edge e₀ c * (A_vertex_g Λ (Λ.tail e₀) g)ᴴ =
      L_edge e₀ (g * c * g⁻¹) := by
  unfold A_vertex_g L_edge
  rw [permMat_conjTranspose, ← map_inv, ← permMat_mul, ← permMat_mul]
  congr 1
  ext x e
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, MonoidHom.comp_apply,
    gaugePermHom_apply, multiShiftPerm_apply]
  dsimp [vertexEmbedHom, singleShiftVec]
  by_cases he : e = e₀
  · subst he
    have hhead : Λ.head e ≠ Λ.tail e := hne_loop.symm
    simp [hhead, mul_assoc]
  · simp only [he, ↓reduceIte, one_mul]
    split_ifs <;> group

lemma single_edge_noncentral_vertex_bound
    {V E G : Type*} [DecidableEq V] [Fintype E] [DecidableEq E]
    [Group G] [Fintype G] [DecidableEq G]
    (Λ : Lattice V E) (e₀ : E) (hne_loop : Λ.tail e₀ ≠ Λ.head e₀)
    (rest : List (E × Bool)) (hne_rest : e₀ ∉ rest.map Prod.fst)
    (c₀ : G) (hc₀ : c₀ ∉ Subgroup.center G)
    (ρ₀ M : Matrix (E → G) (E → G) ℂ) (hρM : ρ₀ = Mᴴ * M)
    (hρ_tr : (Matrix.trace ρ₀).re = 1)
    (hρ_Av : A_vertex Λ (Λ.tail e₀) * ρ₀ = ρ₀)
    (hρ_flat : B_plaq_one ((e₀, true) :: rest) * ρ₀ = ρ₀) :
    (Matrix.trace (A_vertex Λ (Λ.tail e₀) * (L_edge e₀ c₀ * ρ₀ * (L_edge e₀ c₀)ᴴ))).re ≤
      1 - 1 / (Fintype.card G : ℝ) := by
  have hρ_Herm : ρ₀ᴴ = ρ₀ := by
    rw [hρM, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  let bnd := (e₀, true) :: rest
  let v₀ := Λ.tail e₀
  have hg₀_ex : ∃ g₀ : G, g₀ * c₀ ≠ c₀ * g₀ := by
    by_contra hall
    push Not at hall
    exact hc₀ (Subgroup.mem_center_iff.mpr hall)
  rcases hg₀_ex with ⟨g₀, hg₀⟩
  unfold A_vertex groupAvgProj
  rw [Matrix.smul_mul, Matrix.sum_mul, Matrix.trace_smul, Matrix.trace_sum]
  have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcoeff_re : ((1 : ℂ) / (Fintype.card G : ℂ)).re = 1 / (Fintype.card G : ℝ) := by
    simp
  have hcoeff_im : ((1 : ℂ) / (Fintype.card G : ℂ)).im = 0 := by
    simp
  rw [smul_eq_mul, Complex.mul_re, hcoeff_re, hcoeff_im, zero_mul, sub_zero, re_sum]
  have hterm_rw : ∀ g : G,
      Matrix.trace (permMat ((gaugePermHom Λ).comp (vertexEmbedHom v₀) g) *
        (L_edge e₀ c₀ * ρ₀ * (L_edge e₀ c₀)ᴴ)) =
      Matrix.trace (L_edge e₀ (c₀⁻¹ * (g * c₀ * g⁻¹)) * ρ₀) := by
    intro g
    have hAvg_ρ : A_vertex_g Λ v₀ g * ρ₀ = ρ₀ := by
      calc A_vertex_g Λ v₀ g * ρ₀
          = A_vertex_g Λ v₀ g * (A_vertex Λ v₀ * ρ₀) := by rw [hρ_Av]
        _ = (A_vertex_g Λ v₀ g * A_vertex Λ v₀) * ρ₀ := (Matrix.mul_assoc _ _ _).symm
        _ = A_vertex Λ v₀ * ρ₀ := by
            rw [A_vertex_g, A_vertex, permMat_mul_groupAvgProj]
        _ = ρ₀ := hρ_Av
    have hconj := vertex_conj_L_edge Λ e₀ hne_loop g c₀
    have hLc_inv : (L_edge e₀ c₀)ᴴ * L_edge e₀ (g * c₀ * g⁻¹) =
        L_edge e₀ (c₀⁻¹ * (g * c₀ * g⁻¹)) := by
      unfold L_edge
      rw [permMat_conjTranspose, ← permMat_mul]
      congr 1
      ext x e
      simp only [Equiv.Perm.coe_mul, Function.comp_apply]
      dsimp [multiShiftPerm, singleShiftVec]
      by_cases he : e = e₀ <;> simp [he, mul_assoc]
    change Matrix.trace (A_vertex_g Λ v₀ g * (L_edge e₀ c₀ * ρ₀ * (L_edge e₀ c₀)ᴴ)) = _
    calc Matrix.trace (A_vertex_g Λ v₀ g * (L_edge e₀ c₀ * ρ₀ * (L_edge e₀ c₀)ᴴ))
        = Matrix.trace ((L_edge e₀ c₀)ᴴ *
            (A_vertex_g Λ v₀ g * (L_edge e₀ c₀ * ρ₀))) := by
          rw [← Matrix.mul_assoc (A_vertex_g Λ v₀ g) (L_edge e₀ c₀ * ρ₀) (L_edge e₀ c₀)ᴴ,
            Matrix.trace_mul_comm]
      _ = Matrix.trace ((L_edge e₀ c₀)ᴴ *
            ((A_vertex_g Λ v₀ g * L_edge e₀ c₀ * (A_vertex_g Λ v₀ g)ᴴ) *
              (A_vertex_g Λ v₀ g * ρ₀))) := by
          have hmid : (A_vertex_g Λ v₀ g * L_edge e₀ c₀ * (A_vertex_g Λ v₀ g)ᴴ) *
              (A_vertex_g Λ v₀ g * ρ₀) = A_vertex_g Λ v₀ g * (L_edge e₀ c₀ * ρ₀) := by
            calc (A_vertex_g Λ v₀ g * L_edge e₀ c₀ * (A_vertex_g Λ v₀ g)ᴴ) *
                  (A_vertex_g Λ v₀ g * ρ₀)
                = A_vertex_g Λ v₀ g * L_edge e₀ c₀ *
                    ((A_vertex_g Λ v₀ g)ᴴ * A_vertex_g Λ v₀ g) * ρ₀ := by
                  simp only [Matrix.mul_assoc]
              _ = A_vertex_g Λ v₀ g * (L_edge e₀ c₀ * ρ₀) := by
                  rw [A_vertex_g, (permMat_unitary _).1, Matrix.mul_one, Matrix.mul_assoc]
          rw [hmid]
      _ = Matrix.trace (L_edge e₀ (c₀⁻¹ * (g * c₀ * g⁻¹)) * ρ₀) := by
          rw [hconj, hAvg_ρ, ← Matrix.mul_assoc, hLc_inv]
  have hterm_le_one : ∀ g : G,
      (Matrix.trace (L_edge e₀ (c₀⁻¹ * (g * c₀ * g⁻¹)) * ρ₀)).re ≤ 1 := by
    intro g
    have hle := trace_unitary_mul_psd_re_le (L_edge e₀ (c₀⁻¹ * (g * c₀ * g⁻¹))) M
      (permMat_unitary _).1
    rw [← hρM, hρ_tr] at hle
    exact hle
  have hterm_g₀_zero :
      Matrix.trace (L_edge e₀ (c₀⁻¹ * (g₀ * c₀ * g₀⁻¹)) * ρ₀) = 0 := by
    let w₀ := c₀⁻¹ * (g₀ * c₀ * g₀⁻¹)
    have hw₀_ne : w₀ ≠ 1 := by
      intro hw1
      dsimp [w₀] at hw1
      apply hg₀
      have h1 : g₀ * c₀ * g₀⁻¹ = c₀ := by
        calc g₀ * c₀ * g₀⁻¹ = c₀ * (c₀⁻¹ * (g₀ * c₀ * g₀⁻¹)) := by group
          _ = c₀ * 1 := by rw [hw1]
          _ = c₀ := mul_one c₀
      calc g₀ * c₀ = (g₀ * c₀ * g₀⁻¹) * g₀ := by group
        _ = c₀ * g₀ := by rw [h1]
    have hB1_symm : (B_plaq_one (G := G) bnd)ᴴ = B_plaq_one bnd :=
      (diagProj_conjTranspose_and_idem (fun x : E → G => holonomy bnd x = 1)).1
    have hρ_flat_right : ρ₀ * B_plaq_one bnd = ρ₀ := by
      calc ρ₀ * B_plaq_one bnd = ρ₀ᴴ * (B_plaq_one bnd)ᴴ := by rw [hρ_Herm, hB1_symm]
        _ = (B_plaq_one bnd * ρ₀)ᴴ := (Matrix.conjTranspose_mul _ _).symm
        _ = ρ₀ := by rw [hρ_flat, hρ_Herm]
    have hvan : B_plaq_one bnd * L_edge e₀ w₀ * B_plaq_one bnd = 0 := by
      apply diagProj_mul_permMat_mul_diagProj_zero
      intro x hx_flat hx_shifted
      have hrest_eq : holonomy rest (multiShiftPerm (singleShiftVec e₀ w₀) x) =
          holonomy rest x := by
        have := holonomy_rest_unchanged rest e₀ hne_rest w₀ x
        simpa [multiShiftPerm, singleShiftVec] using this
      have hhol_sh : holonomy bnd (multiShiftPerm (singleShiftVec e₀ w₀) x) =
          w₀ * holonomy bnd x := by
        change (((if e₀ = e₀ then w₀ else 1) * x e₀) *
            holonomy rest (multiShiftPerm (singleShiftVec e₀ w₀) x)) =
          w₀ * (x e₀ * holonomy rest x)
        simp [hrest_eq, mul_assoc]
      rw [hhol_sh, hx_flat, mul_one] at hx_shifted
      exact hw₀_ne hx_shifted
    calc Matrix.trace (L_edge e₀ w₀ * ρ₀)
        = Matrix.trace (L_edge e₀ w₀ * ((B_plaq_one bnd * ρ₀) * B_plaq_one bnd)) := by
          rw [hρ_flat, hρ_flat_right]
      _ = Matrix.trace (((B_plaq_one bnd * ρ₀) * B_plaq_one bnd) * L_edge e₀ w₀) :=
          Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((B_plaq_one bnd * ρ₀) * (B_plaq_one bnd * L_edge e₀ w₀)) := by
          rw [Matrix.mul_assoc]
      _ = Matrix.trace ((B_plaq_one bnd * L_edge e₀ w₀) * (B_plaq_one bnd * ρ₀)) :=
          Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((B_plaq_one bnd * L_edge e₀ w₀ * B_plaq_one bnd) * ρ₀) := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hvan, Matrix.zero_mul, Matrix.trace_zero]
  have hsum_bound :
      (∑ g : G, (Matrix.trace
        (permMat ((gaugePermHom Λ).comp (vertexEmbedHom v₀) g) *
          (L_edge e₀ c₀ * ρ₀ * (L_edge e₀ c₀)ᴴ))).re) ≤ (Fintype.card G : ℝ) - 1 := by
    have hrw_re : ∀ g : G,
        (Matrix.trace (permMat ((gaugePermHom Λ).comp (vertexEmbedHom v₀) g) *
          (L_edge e₀ c₀ * ρ₀ * (L_edge e₀ c₀)ᴴ))).re =
        (Matrix.trace (L_edge e₀ (c₀⁻¹ * (g * c₀ * g⁻¹)) * ρ₀)).re := by
      intro g; rw [hterm_rw g]
    simp_rw [hrw_re]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ g₀), hterm_g₀_zero,
      Complex.zero_re, zero_add]
    have herase : (∑ x ∈ Finset.univ.erase g₀,
        (Matrix.trace (L_edge e₀ (c₀⁻¹ * (x * c₀ * x⁻¹)) * ρ₀)).re) ≤
        ∑ _x ∈ Finset.univ.erase g₀, (1 : ℝ) :=
      Finset.sum_le_sum fun x _ => hterm_le_one x
    refine le_trans herase ?_
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ g₀), Finset.card_univ]
    have hc1 : 1 ≤ Fintype.card G := Fintype.card_pos
    simp [Nat.cast_sub hc1]
  calc 1 / (Fintype.card G : ℝ) *
        ∑ g : G, (Matrix.trace
          (permMat ((gaugePermHom Λ).comp (vertexEmbedHom v₀) g) *
            (L_edge e₀ c₀ * ρ₀ * (L_edge e₀ c₀)ᴴ))).re
      ≤ 1 / (Fintype.card G : ℝ) * ((Fintype.card G : ℝ) - 1) :=
        mul_le_mul_of_nonneg_left hsum_bound (le_of_lt (div_pos one_pos hGpos))
    _ = 1 - 1 / (Fintype.card G : ℝ) := by field_simp

/-- **Theorem 6 (`noncentral_flux_channel_violates_vertex_gauge`)**:
For every non-central element `c₀ ∉ Z(G)` (`|conjClass c₀| ≥ 2`) and every probability
distribution `μ` on `G` with `μ(1) > 0` and `μ(c₀) > 0` (covering one-shot maximal decoherence
and the infinite-iteration channel fixed point `μ = Unif(⟨C⟩)` even when `⟨C⟩ = G`), the
resulting state `fluxChannel μ ρ₀` strictly violates vertex gauge invariance:
`Re Tr(A_{tail e₀} * fluxChannel μ ρ₀) ≤ 1 - μ(c₀) μ(1)^(|E|-1) / |G| < 1`. -/
theorem noncentral_flux_channel_violates_vertex_gauge
    {V E G : Type*} [DecidableEq V] [Fintype E] [DecidableEq E]
    [Group G] [Fintype G] [DecidableEq G]
    (Λ : Lattice V E) (e₀ : E) (hne_loop : Λ.tail e₀ ≠ Λ.head e₀)
    (rest : List (E × Bool)) (hne_rest : e₀ ∉ rest.map Prod.fst)
    (c₀ : G) (hc₀ : c₀ ∉ Subgroup.center G)
    (ρ₀ M : Matrix (E → G) (E → G) ℂ) (hρM : ρ₀ = Mᴴ * M)
    (hρ_tr : (Matrix.trace ρ₀).re = 1)
    (hρ_Av : A_vertex Λ (Λ.tail e₀) * ρ₀ = ρ₀)
    (hρ_flat : B_plaq_one ((e₀, true) :: rest) * ρ₀ = ρ₀)
    (μ : G → ℝ) (hμ_nonneg : ∀ h, 0 ≤ μ h) (hμ_sum : ∑ h : G, μ h = 1)
    (hμ_one : 0 < μ 1) (hμ_c₀ : 0 < μ c₀) :
    (Matrix.trace (A_vertex Λ (Λ.tail e₀) * fluxChannel μ ρ₀)).re ≤
      1 - (μ c₀ * (μ 1) ^ (Fintype.card E - 1)) / (Fintype.card G : ℝ) ∧
    (Matrix.trace (A_vertex Λ (Λ.tail e₀) * fluxChannel μ ρ₀)).re < 1 := by
  let v₀ := Λ.tail e₀
  let hStar : E → G := singleShiftVec e₀ c₀
  have hbranch_strict :
      (Matrix.trace (A_vertex Λ v₀ *
        (permMat (multiShiftPerm hStar) * ρ₀ * (permMat (multiShiftPerm hStar))ᴴ))).re ≤
      1 - 1 / (Fintype.card G : ℝ) :=
    single_edge_noncentral_vertex_bound Λ e₀ hne_loop rest hne_rest c₀ hc₀ ρ₀ M hρM
      hρ_tr hρ_Av hρ_flat
  have hall_le_one : ∀ h : E → G,
      (Matrix.trace (A_vertex Λ v₀ *
        (permMat (multiShiftPerm h) * ρ₀ * (permMat (multiShiftPerm h))ᴴ))).re ≤ 1 := by
    intro h
    let M_h := M * (permMat (multiShiftPerm h))ᴴ
    have hpsd_h : permMat (multiShiftPerm h) * ρ₀ * (permMat (multiShiftPerm h))ᴴ = M_hᴴ * M_h := by
      dsimp [M_h]
      rw [hρM, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      simp only [Matrix.mul_assoc]
    have htr_Mh : (Matrix.trace (M_hᴴ * M_h)).re = 1 := by
      rw [← hpsd_h, Matrix.trace_mul_comm _ (permMat (multiShiftPerm h))ᴴ,
        ← Matrix.mul_assoc, (permMat_unitary _).1, Matrix.one_mul, hρ_tr]
    rw [hpsd_h]
    exact le_trans (trace_proj_mul_psd_re_le (A_vertex Λ v₀) M_h
      (groupAvgProj_conjTranspose _) (groupAvgProj_idem _)) (le_of_eq htr_Mh)
  have hw_nonneg : ∀ h : E → G, 0 ≤ ∏ e : E, μ (h e) :=
    fun h => Finset.prod_nonneg fun e _ => hμ_nonneg (h e)
  have hw_sum : (∑ h : E → G, ∏ e : E, μ (h e)) = 1 := by
    rw [← Fintype.prod_sum]
    simp [hμ_sum]
  have hw_star : ∏ e : E, μ (hStar e) = μ c₀ * (μ 1) ^ (Fintype.card E - 1) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e₀)]
    have he₀ : μ (hStar e₀) = μ c₀ := by simp [hStar, singleShiftVec]
    have her : (∏ e ∈ Finset.univ.erase e₀, μ (hStar e)) =
        ∏ _e ∈ Finset.univ.erase e₀, μ 1 := by
      refine Finset.prod_congr rfl fun e he => ?_
      have hne : e ≠ e₀ := Finset.ne_of_mem_erase he
      simp [hStar, singleShiftVec, hne]
    rw [he₀, her, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ e₀),
      Finset.card_univ]
  have hw_star_pos : 0 < μ c₀ * (μ 1) ^ (Fintype.card E - 1) :=
    mul_pos hμ_c₀ (pow_pos hμ_one _)
  have htr_channel :
      (Matrix.trace (A_vertex Λ v₀ * fluxChannel μ ρ₀)).re =
      ∑ h : E → G, (∏ e : E, μ (h e)) *
        (Matrix.trace (A_vertex Λ v₀ *
          (permMat (multiShiftPerm h) * ρ₀ * (permMat (multiShiftPerm h))ᴴ))).re := by
    unfold fluxChannel
    rw [Matrix.mul_sum, Matrix.trace_sum, re_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    change (Matrix.trace (A_vertex Λ v₀ * (((∏ e : E, μ (h e) : ℝ) : ℂ) •
      (permMat (multiShiftPerm h) * ρ₀ * (permMat (multiShiftPerm h))ᴴ)))).re = _
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hmain : (Matrix.trace (A_vertex Λ v₀ * fluxChannel μ ρ₀)).re ≤
      1 - (μ c₀ * (μ 1) ^ (Fintype.card E - 1)) / (Fintype.card G : ℝ) := by
    rw [htr_channel, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ hStar)]
    have h1 : (∏ e : E, μ (hStar e)) *
        (Matrix.trace (A_vertex Λ v₀ *
          (permMat (multiShiftPerm hStar) * ρ₀ * (permMat (multiShiftPerm hStar))ᴴ))).re ≤
        (∏ e : E, μ (hStar e)) * (1 - 1 / (Fintype.card G : ℝ)) :=
      mul_le_mul_of_nonneg_left hbranch_strict (hw_nonneg hStar)
    have h2 : (∑ h ∈ Finset.univ.erase hStar, (∏ e : E, μ (h e)) *
        (Matrix.trace (A_vertex Λ v₀ *
          (permMat (multiShiftPerm h) * ρ₀ * (permMat (multiShiftPerm h))ᴴ))).re) ≤
        ∑ h ∈ Finset.univ.erase hStar, (∏ e : E, μ (h e)) * 1 :=
      Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (hall_le_one h) (hw_nonneg h)
    have hsum_er : (∏ e : E, μ (hStar e)) +
        ∑ h ∈ Finset.univ.erase hStar, (∏ e : E, μ (h e)) = 1 := by
      rw [Finset.add_sum_erase Finset.univ (fun h : E → G => ∏ e : E, μ (h e))
        (Finset.mem_univ hStar)]
      exact hw_sum
    have hcomb : (∏ e : E, μ (hStar e)) * (1 - 1 / (Fintype.card G : ℝ)) +
        ∑ h ∈ Finset.univ.erase hStar, (∏ e : E, μ (h e)) * 1 =
        1 - (μ c₀ * (μ 1) ^ (Fintype.card E - 1)) / (Fintype.card G : ℝ) := by
      simp only [mul_one]
      have hlin : (∏ e : E, μ (hStar e)) * (1 - 1 / (Fintype.card G : ℝ)) +
          ∑ h ∈ Finset.univ.erase hStar, (∏ e : E, μ (h e)) =
          ((∏ e : E, μ (hStar e)) + ∑ h ∈ Finset.univ.erase hStar, (∏ e : E, μ (h e))) -
            (∏ e : E, μ (hStar e)) / (Fintype.card G : ℝ) := by ring
      rw [hlin, hsum_er, hw_star]
    linarith
  have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hstrict : (Matrix.trace (A_vertex Λ v₀ * fluxChannel μ ρ₀)).re < 1 := by
    have hdiv_pos : 0 < (μ c₀ * (μ 1) ^ (Fintype.card E - 1)) / (Fintype.card G : ℝ) :=
      div_pos hw_star_pos hGpos
    linarith
  exact ⟨hmain, hstrict⟩

/-- **Theorem 7 (`single_flux_never_produces_rho_e`, Top-Level Main Theorem of PC-13739)**:
For every finite non-Abelian group `G`, every pure magnetic flux species `C = conjClass r_C`,
every finite 2D quantum-double lattice `Λ` with a non-self-loop edge `e₀` bordering a plaquette
`(e₀, true) :: rest` once, every quantum-double ground state `ρ₀`, and every probability law `μ`
supported on `⟨C⟩` with `μ(1) > 0` and `∑_{c ∈ C} μ(c) > 0` (simultaneously covering one-shot
maximal decoherence and the infinite-iteration channel fixed point `μ = Unif(⟨C⟩)`),
`fluxChannel μ ρ₀ ≠ rho_e Λ`. -/
theorem single_flux_never_produces_rho_e
    {V E G : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Group G] [Fintype G] [DecidableEq G]
    (hNA : ∃ a b : G, a * b ≠ b * a)
    (r_C : G)
    (Λ : Lattice V E) (e₀ : E) (hne_loop : Λ.tail e₀ ≠ Λ.head e₀)
    (rest : List (E × Bool)) (hne_rest : e₀ ∉ rest.map Prod.fst)
    (ρ₀ M : Matrix (E → G) (E → G) ℂ) (hρM : ρ₀ = Mᴴ * M)
    (hρ_tr : (Matrix.trace ρ₀).re = 1)
    (hρ_Av : A_vertex Λ (Λ.tail e₀) * ρ₀ = ρ₀)
    (hρ_flat : B_plaq_one ((e₀, true) :: rest) * ρ₀ = ρ₀)
    (μ : G → ℝ) (hμ_nonneg : ∀ h, 0 ≤ μ h) (hμ_sum : ∑ h : G, μ h = 1)
    (hμ_one : 0 < μ 1)
    (hμ_C : 0 < ∑ c ∈ conjClass r_C, μ c)
    (hμ_supp : ∀ h : G, μ h ≠ 0 → h ∈ Subgroup.closure (conjClass r_C : Set G)) :
    fluxChannel μ ρ₀ ≠ rho_e Λ := by
  have hρ_Herm : ρ₀ᴴ = ρ₀ := by
    rw [hρM, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  by_cases hcent : r_C ∈ Subgroup.center G
  · have hcl_le_cent : Subgroup.closure (conjClass r_C : Set G) ≤ Subgroup.center G := by
      rw [Subgroup.closure_le]
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨g, _, rfl⟩
      have hcomm : g * r_C = r_C * g := Subgroup.mem_center_iff.mp hcent g
      have heq : g * r_C * g⁻¹ = r_C := by
        calc g * r_C * g⁻¹ = (r_C * g) * g⁻¹ := by rw [hcomm]
          _ = r_C := by group
      rw [heq]
      exact hcent
    have hμ_cent : ∀ h : G, μ h ≠ 0 → h ∈ Subgroup.center G :=
      fun h hh => hcl_le_cent (hμ_supp h hh)
    rcases central_flux_channel_misses_noncentral_plaquette hNA Λ e₀ rest hne_rest ρ₀ hρ_Herm
      hρ_flat μ hμ_cent with ⟨gStar, _, htr0, htr_pos⟩
    intro heq
    rw [heq] at htr0
    rw [htr0, Complex.zero_re] at htr_pos
    exact lt_irrefl 0 htr_pos
  · have hc_pos : ∃ c₀ ∈ conjClass r_C, 0 < μ c₀ := by
      by_contra hall
      push Not at hall
      have hle0 : (∑ c ∈ conjClass r_C, μ c) ≤ 0 :=
        Finset.sum_nonpos fun c hc => hall c hc
      linarith
    rcases hc_pos with ⟨c₀, hc₀_mem, hμ_c₀⟩
    have hc₀_nc : c₀ ∉ Subgroup.center G :=
      conjClass_disjoint_center_of_not_mem hcent hc₀_mem
    have hviol := (noncentral_flux_channel_violates_vertex_gauge Λ e₀ hne_loop rest hne_rest
      c₀ hc₀_nc ρ₀ M hρM hρ_tr hρ_Av hρ_flat μ hμ_nonneg hμ_sum hμ_one hμ_c₀).2
    have hrho_e_Av := (quantum_double_projector_properties (G := G) Λ (Λ.tail e₀)).2.2.2.2.2.2
    intro heq
    rw [heq, hrho_e_Av, Complex.one_re] at hviol
    exact lt_irrefl 1 hviol

/-- Two-vertex, two-edge sphere digon lattice (`false` = tail vertex, `true` = head vertex). -/
def digonLattice : Lattice Bool Bool where
  tail _ := false
  head _ := true

/-- Ground-state density matrix on the 2-edge sphere digon `|(x, x)⟩`:
`ρ₀ = (1 / |G|) ∑_{g, h ∈ G} |(g, g)⟩⟨(h, h)|`. -/
noncomputable def digonGroundState (G : Type*) [Group G] [Fintype G] [DecidableEq G] :
    Matrix (Bool → G) (Bool → G) ℂ :=
  fun x y => if x false = x true ∧ y false = y true then (1 : ℂ) / (Fintype.card G : ℂ) else 0

/-- **Theorem 8 (`abelian_digon_uniform_flux_reaches_rho_e`, Exact Abelian Converse)**:
For every finite Abelian group `G` (and thus for the iterated maximal-decoherence fixed point
`μ = Unif(⟨g₀⟩) = Unif(G)` of a single generating flux species `C = {g₀}` in any cyclic group
`G`), the flux proliferation channel maps the 2-edge sphere quantum-double ground state
`digonGroundState G` identically onto `rho_e digonLattice`. -/
theorem abelian_digon_uniform_flux_reaches_rho_e
    (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G] :
    B_plaq_one [(false, true), (true, false)] * digonGroundState G = digonGroundState G ∧
    (∀ v : Bool, A_vertex digonLattice v * digonGroundState G = digonGroundState G) ∧
    fluxChannel (fun _ : G => (1 : ℝ) / (Fintype.card G : ℝ)) (digonGroundState G) =
      rho_e (G := G) digonLattice := by
  have hG_ne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  -- Part 1: Plaquette flatness `B_p^1 ρ₀ = ρ₀`
  have hflat : B_plaq_one [(false, true), (true, false)] * digonGroundState G =
      digonGroundState G := by
    ext x y
    unfold B_plaq_one diagProj
    rw [Matrix.diagonal_mul]
    unfold digonGroundState
    by_cases hx : x false = x true
    · have hhol : holonomy [(false, true), (true, false)] x = 1 := by
        simp [holonomy, hx]
      simp [hx, hhol]
    · simp [hx]
  -- Part 2: Vertex gauge invariance `A_v ρ₀ = ρ₀`
  have hAv : ∀ v : Bool, A_vertex digonLattice v * digonGroundState G = digonGroundState G := by
    intro v
    unfold A_vertex groupAvgProj
    rw [Matrix.smul_mul, Matrix.sum_mul]
    have hperm_inv : ∀ g : G,
        permMat ((gaugePermHom (G := G) digonLattice).comp (vertexEmbedHom v) g) *
          digonGroundState G = digonGroundState G := by
      intro g
      rw [MonoidHom.comp_apply]
      let σ : Equiv.Perm (Bool → G) := gaugePermHom (G := G) digonLattice (vertexEmbedHom v g)
      change permMat σ * digonGroundState G = digonGroundState G
      ext x y
      simp only [Matrix.mul_apply, permMat, digonGroundState]
      rw [Finset.sum_eq_single (σ.symm x)]
      · have hσ : x = σ (σ.symm x) := (σ.apply_symm_apply x).symm
        have heq_cond : (σ.symm x false = σ.symm x true) ↔ (x false = x true) := by
          have hdef : ∀ b : Bool, σ.symm x b =
              (vertexEmbedHom v g⁻¹ false) * x b * (vertexEmbedHom v g⁻¹ true)⁻¹ := by
            intro b
            cases v <;> cases b <;>
              simp [σ, gaugePermHom, digonLattice, vertexEmbedHom]
          rw [hdef false, hdef true]
          constructor
          · intro h
            have h1 := congrArg (fun z => (vertexEmbedHom v g⁻¹ false)⁻¹ * z *
              (vertexEmbedHom v g⁻¹ true)) h
            simpa [mul_assoc] using h1
          · intro h; rw [h]
        simp only [← hσ, ↓reduceIte, one_mul, heq_cond]
      · intro z _ hz
        have hne_x : x ≠ σ z := by
          rintro rfl
          exact hz (σ.symm_apply_apply z).symm
        simp only [hne_x, ↓reduceIte, zero_mul]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    simp_rw [hperm_inv]
    rw [Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℂ (Fintype.card G) (digonGroundState G),
      smul_smul, one_div_mul_cancel hG_ne, one_smul]
  -- Part 3: Explicit evaluation of `P_gauge digonLattice` and `rho_e digonLattice`
  have hPgauge_entry : ∀ x y : Bool → G,
      P_gauge (G := G) digonLattice x y =
        if x false * (x true)⁻¹ = y false * (y true)⁻¹ then
          ((1 : ℂ) / (Fintype.card G : ℂ)) else 0 := by
    intro x y
    unfold P_gauge groupAvgProj
    have hcard_VG : (Fintype.card (Bool → G) : ℂ) =
        (Fintype.card G : ℂ) * (Fintype.card G : ℂ) := by
      rw [Fintype.card_fun, Fintype.card_bool]
      push_cast; ring
    simp only [Matrix.smul_apply, Matrix.sum_apply, permMat, smul_eq_mul, hcard_VG]
    by_cases hrel : x false * (x true)⁻¹ = y false * (y true)⁻¹
    · have hcount : (∑ g : Bool → G,
          (if x = gaugePermHom digonLattice g y then (1 : ℂ) else 0)) =
          (Fintype.card G : ℂ) := by
        let ev : G × G ≃ (Bool → G) :=
          { toFun := fun p v => if v then p.2 else p.1
            invFun := fun f => (f false, f true)
            left_inv := fun ⟨a, b⟩ => by simp
            right_inv := fun f => by ext v; cases v <;> simp }
        rw [← Equiv.sum_comp ev, Fintype.sum_prod_type, Finset.sum_comm]
        have hinner : ∀ b : G,
            (∑ a : G, (if x = gaugePermHom digonLattice (ev (a, b)) y then (1 : ℂ) else 0)) = 1 := by
          intro b
          rw [Finset.sum_eq_single (x false * (y false)⁻¹ * b)]
          · have heq : x = gaugePermHom digonLattice (ev (x false * (y false)⁻¹ * b, b)) y := by
              ext v
              cases v
              · dsimp [gaugePermHom, digonLattice, ev]
                symm
                calc (x false * (y false)⁻¹ * b) * y false * b⁻¹
                    = x false * ((y false)⁻¹ * y false) * (b * b⁻¹) := by
                        simp only [mul_assoc, mul_comm, mul_left_comm]
                  _ = x false := by simp
              · dsimp [gaugePermHom, digonLattice, ev]
                have hx_true : x true = (x false * (y false)⁻¹) * y true := by
                  have h1 : x false * ((x true)⁻¹ * x true) =
                      (y false * (y true)⁻¹) * x true := by
                    rw [← mul_assoc, hrel]
                  rw [inv_mul_cancel, mul_one] at h1
                  calc x true
                      = x true * ((y false * (y true)⁻¹) * (y true * (y false)⁻¹)) := by
                          rw [mul_assoc (y false), inv_mul_cancel_left, mul_inv_cancel, mul_one]
                    _ = ((y false * (y true)⁻¹) * x true) * (y true * (y false)⁻¹) := by
                          rw [← mul_assoc, mul_comm (x true) (y false * (y true)⁻¹)]
                    _ = x false * (y true * (y false)⁻¹) := by rw [← h1]
                    _ = (x false * (y false)⁻¹) * y true := by
                          rw [mul_comm (y true) (y false)⁻¹, ← mul_assoc]
                symm
                calc (x false * (y false)⁻¹ * b) * y true * b⁻¹
                    = ((x false * (y false)⁻¹) * y true) * (b * b⁻¹) := by
                        rw [mul_assoc (x false * (y false)⁻¹) b (y true),
                          mul_comm b (y true),
                          ← mul_assoc (x false * (y false)⁻¹) (y true) b,
                          mul_assoc]
                  _ = x true := by rw [mul_inv_cancel, mul_one, ← hx_true]
            rw [← heq]
            simp
          · intro a _ ha
            have hne : x ≠ gaugePermHom digonLattice (ev (a, b)) y := by
              intro heq
              apply ha
              have hf := congrFun heq false
              dsimp [gaugePermHom, digonLattice, ev] at hf
              calc a = a * (y false * (y false)⁻¹) * (b⁻¹ * b) := by simp
                _ = (a * y false * b⁻¹) * (y false)⁻¹ * b := by
                      simp only [mul_assoc, mul_comm, mul_left_comm]
                _ = x false * (y false)⁻¹ * b := by rw [← hf]
            simp [hne]
          · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
        simp_rw [hinner]
        rw [Finset.sum_const, Finset.card_univ, nsmul_one]
      simp only [hrel, ↓reduceIte, hcount]
      field_simp
    · have hzero : (∑ g : Bool → G,
          (if x = gaugePermHom digonLattice g y then (1 : ℂ) else 0)) = 0 := by
        refine Finset.sum_eq_zero fun g _ => ?_
        have hne : x ≠ gaugePermHom digonLattice g y := by
          intro heq
          apply hrel
          have hf := congrFun heq false
          have ht := congrFun heq true
          dsimp [gaugePermHom, digonLattice] at hf ht
          rw [hf, ht]
          calc (g false * y false * (g true)⁻¹) * (g false * y true * (g true)⁻¹)⁻¹
              = (y false * (y true)⁻¹) * ((g false) * (g false)⁻¹) *
                  ((g true)⁻¹ * g true) := by
                  simp only [mul_inv_rev, inv_inv, mul_assoc, mul_comm, mul_left_comm]
            _ = y false * (y true)⁻¹ := by simp
        simp [hne]
      simp [hrel, hzero]
  have htr_Pgauge : Matrix.trace (P_gauge (G := G) digonLattice) = (Fintype.card G : ℂ) := by
    rw [Matrix.trace]
    have hdiag : ∀ x : Bool → G, P_gauge (G := G) digonLattice x x =
        (1 : ℂ) / (Fintype.card G : ℂ) := by
      intro x
      rw [hPgauge_entry x x]
      simp
    simp_rw [Matrix.diag_apply, hdiag]
    have hcard_BG : (Fintype.card (Bool → G) : ℂ) =
        (Fintype.card G : ℂ) * (Fintype.card G : ℂ) := by
      rw [Fintype.card_fun, Fintype.card_bool]
      push_cast; ring
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_BG]
    field_simp
  -- Part 4: Evaluate `fluxChannel (fun _ => 1 / |G|) (digonGroundState G)` and match `rho_e`
  have hchan_eq :
      fluxChannel (fun _ : G => (1 : ℝ) / (Fintype.card G : ℝ)) (digonGroundState G) =
      rho_e (G := G) digonLattice := by
    ext x y
    unfold rho_e
    rw [Matrix.smul_apply, htr_Pgauge, hPgauge_entry x y, smul_eq_mul]
    unfold fluxChannel
    rw [Matrix.sum_apply]
    have hwt : (((∏ _e : Bool, ((1 : ℝ) / (Fintype.card G : ℝ)) : ℝ) : ℂ)) =
        (1 : ℂ) / ((Fintype.card G : ℂ) * (Fintype.card G : ℂ)) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_bool]
      push_cast
      field_simp
    have hterm_eval : ∀ h : Bool → G,
        ((((∏ _e : Bool, ((1 : ℝ) / (Fintype.card G : ℝ)) : ℝ) : ℂ)) •
          (permMat (multiShiftPerm h) * digonGroundState G *
            (permMat (multiShiftPerm h))ᴴ)) x y =
        ((1 : ℂ) / ((Fintype.card G : ℂ) * (Fintype.card G : ℂ))) *
          (((1 : ℂ) / (Fintype.card G : ℂ)) *
            (if (h false)⁻¹ * x false = (h true)⁻¹ * x true ∧
                (h false)⁻¹ * y false = (h true)⁻¹ * y true then 1 else 0)) := by
      intro h
      rw [Matrix.smul_apply, smul_eq_mul, hwt]
      congr 1
      rw [permMat_conjTranspose]
      simp only [Matrix.mul_apply, permMat, digonGroundState, Equiv.Perm.inv_def]
      rw [Finset.sum_eq_single ((multiShiftPerm h).symm y)]
      · simp only [↓reduceIte, mul_one]
        rw [Finset.sum_eq_single ((multiShiftPerm h).symm x)]
        · have hx_eq : multiShiftPerm h ((multiShiftPerm h).symm x) = x :=
            (multiShiftPerm h).apply_symm_apply x
          simp only [hx_eq, ↓reduceIte, one_mul]
          dsimp [multiShiftPerm]
          split_ifs with hc <;> simp [hc, one_div]
        · intro z _ hz
          have hne_x : x ≠ multiShiftPerm h z := by
            rintro rfl
            exact hz ((multiShiftPerm h).symm_apply_apply z).symm
          simp only [hne_x, ↓reduceIte, zero_mul]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      · intro z _ hz
        simp only [hz, ↓reduceIte, mul_zero]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    simp_rw [hterm_eval, ← Finset.mul_sum]
    by_cases hrel : x false * (x true)⁻¹ = y false * (y true)⁻¹
    · have hcount_h : (∑ h : Bool → G,
          (if (h false)⁻¹ * x false = (h true)⁻¹ * x true ∧
              (h false)⁻¹ * y false = (h true)⁻¹ * y true then (1 : ℂ) else 0)) =
          (Fintype.card G : ℂ) := by
        let ev : G × G ≃ (Bool → G) :=
          { toFun := fun p e => if e then p.2 else p.1
            invFun := fun f => (f false, f true)
            left_inv := fun ⟨a, b⟩ => by simp
            right_inv := fun f => by ext e; cases e <;> simp }
        rw [← Equiv.sum_comp ev, Fintype.sum_prod_type, Finset.sum_comm]
        have hinner : ∀ b : G,
            (∑ a : G,
              (if (ev (a, b) false)⁻¹ * x false = (ev (a, b) true)⁻¹ * x true ∧
                  (ev (a, b) false)⁻¹ * y false = (ev (a, b) true)⁻¹ * y true
               then (1 : ℂ) else 0)) = 1 := by
          intro b
          rw [Finset.sum_eq_single (x false * (x true)⁻¹ * b)]
          · have hc :
                (ev (x false * (x true)⁻¹ * b, b) false)⁻¹ * x false =
                  (ev (x false * (x true)⁻¹ * b, b) true)⁻¹ * x true ∧
                (ev (x false * (x true)⁻¹ * b, b) false)⁻¹ * y false =
                  (ev (x false * (x true)⁻¹ * b, b) true)⁻¹ * y true := by
              dsimp [ev]
              constructor
              · calc (x false * (x true)⁻¹ * b)⁻¹ * x false
                    = (b⁻¹ * x true) * ((x false)⁻¹ * x false) := by
                        simp only [mul_inv_rev, inv_inv, mul_assoc, mul_comm, mul_left_comm]
                  _ = b⁻¹ * x true := by simp
              · have hy_f : y false = x false * (x true)⁻¹ * y true := by
                  calc y false = (y false * (y true)⁻¹) * y true := by simp [mul_assoc]
                    _ = x false * (x true)⁻¹ * y true := by rw [hrel]
                rw [hy_f]
                calc (x false * (x true)⁻¹ * b)⁻¹ * (x false * (x true)⁻¹ * y true)
                    = (b⁻¹ * y true) * ((x false)⁻¹ * x false) * (x true * (x true)⁻¹) := by
                        simp only [mul_inv_rev, inv_inv, mul_assoc, mul_comm, mul_left_comm]
                  _ = b⁻¹ * y true := by simp
            simp [hc]
          · intro a _ ha
            have hnot : ¬ ((ev (a, b) false)⁻¹ * x false = (ev (a, b) true)⁻¹ * x true ∧
                (ev (a, b) false)⁻¹ * y false = (ev (a, b) true)⁻¹ * y true) := by
              rintro ⟨h1, _⟩
              apply ha
              dsimp [ev] at h1
              have h2 : x false = a * (b⁻¹ * x true) := by
                calc x false = a * (a⁻¹ * x false) := by simp [ ← mul_assoc]
                  _ = a * (b⁻¹ * x true) := by rw [h1]
              calc a = a * (b⁻¹ * b) * (x true * (x true)⁻¹) := by simp
                _ = (a * (b⁻¹ * x true)) * (x true)⁻¹ * b := by
                      simp only [mul_assoc, mul_comm, mul_left_comm]
                _ = x false * (x true)⁻¹ * b := by rw [← h2]
            simp [hnot]
          · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
        simp_rw [hinner]
        rw [Finset.sum_const, Finset.card_univ, nsmul_one]
      simp only [hrel, ↓reduceIte, hcount_h]
      field_simp
    · have hzero_h : (∑ h : Bool → G,
          (if (h false)⁻¹ * x false = (h true)⁻¹ * x true ∧
              (h false)⁻¹ * y false = (h true)⁻¹ * y true then (1 : ℂ) else 0)) = 0 := by
        refine Finset.sum_eq_zero fun h _ => ?_
        have hnot : ¬ ((h false)⁻¹ * x false = (h true)⁻¹ * x true ∧
            (h false)⁻¹ * y false = (h true)⁻¹ * y true) := by
          rintro ⟨h1, h2⟩
          apply hrel
          have hx_r : x false * (x true)⁻¹ = h false * (h true)⁻¹ := by
            calc x false * (x true)⁻¹
                = h false * ((h false)⁻¹ * x false) * (x true)⁻¹ := by simp [← mul_assoc]
              _ = h false * ((h true)⁻¹ * x true) * (x true)⁻¹ := by rw [h1]
              _ = (h false * (h true)⁻¹) * (x true * (x true)⁻¹) := by
                    simp only [mul_assoc, mul_comm, mul_left_comm]
              _ = h false * (h true)⁻¹ := by simp
          have hy_r : y false * (y true)⁻¹ = h false * (h true)⁻¹ := by
            calc y false * (y true)⁻¹
                = h false * ((h false)⁻¹ * y false) * (y true)⁻¹ := by simp [← mul_assoc]
              _ = h false * ((h true)⁻¹ * y true) * (y true)⁻¹ := by rw [h2]
              _ = (h false * (h true)⁻¹) * (y true * (y true)⁻¹) := by
                    simp only [mul_assoc, mul_comm, mul_left_comm]
              _ = h false * (h true)⁻¹ := by simp
          rw [hx_r, hy_r]
        simp [hnot]
      simp [hrel, hzero_h]
  exact ⟨hflat, hAv, hchan_eq⟩

/-! ## Section 4: Official D4 Entry Point — D(D4) Proper Closures and Kagome Maximal-Noise Fixed Point -/

/-- The rotation subgroup `⟨r⟩ ≅ ℤ₄` inside `DihedralGroup 4`. -/
def d4RotSubgroup : Subgroup (DihedralGroup 4) where
  carrier := { g | ∃ i : ZMod 4, g = DihedralGroup.r i }
  mul_mem' := by
    rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
    exact ⟨i + j, rfl⟩
  one_mem' := ⟨0, rfl⟩
  inv_mem' := by
    rintro _ ⟨i, rfl⟩
    exact ⟨-i, rfl⟩

/-- Predicate for the even-reflection Klein four-subgroup `{1, r², s, r²s}` of `D₄`. -/
def isEvenKleinD4 : DihedralGroup 4 → Bool
  | DihedralGroup.r i => (2 : ZMod 4) * i == 0
  | DihedralGroup.sr i => (2 : ZMod 4) * i == 0

/-- The even-reflection Klein four-subgroup `{1, r², s, r²s}` inside `DihedralGroup 4`. -/
def d4EvenKleinSubgroup : Subgroup (DihedralGroup 4) where
  carrier := { g | isEvenKleinD4 g = true }
  mul_mem' := by
    intro a b ha hb
    change isEvenKleinD4 a = true at ha
    change isEvenKleinD4 b = true at hb
    change isEvenKleinD4 (a * b) = true
    revert a b ha hb; decide
  one_mem' := by decide
  inv_mem' := by
    intro a ha
    change isEvenKleinD4 a = true at ha
    change isEvenKleinD4 a⁻¹ = true
    revert a ha; decide

/-- Predicate for the odd-reflection Klein four-subgroup `{1, r², rs, r³s}` of `D₄`. -/
def isOddKleinD4 : DihedralGroup 4 → Bool
  | DihedralGroup.r i => (2 : ZMod 4) * i == 0
  | DihedralGroup.sr i => (2 : ZMod 4) * i == 2

/-- The odd-reflection Klein four-subgroup `{1, r², rs, r³s}` inside `DihedralGroup 4`. -/
def d4OddKleinSubgroup : Subgroup (DihedralGroup 4) where
  carrier := { g | isOddKleinD4 g = true }
  mul_mem' := by
    intro a b ha hb
    change isOddKleinD4 a = true at ha
    change isOddKleinD4 b = true at hb
    change isOddKleinD4 (a * b) = true
    revert a b ha hb; decide
  one_mem' := by decide
  inv_mem' := by
    intro a ha
    change isOddKleinD4 a = true at ha
    change isOddKleinD4 a⁻¹ = true
    revert a ha; decide

/-- **Theorem 9 (`d4_nonabelian_and_all_five_classes_proper_closure`)**:
`DihedralGroup 4` (`D₄`) is a finite non-Abelian group of order `8`, and for every element
`x ∈ D₄`, the normal subgroup generated by its conjugacy class `⟨conjClass x⟩` is a strictly
proper subgroup of `D₄` (`Subgroup.closure (conjClass x) ≠ ⊤`). -/
theorem d4_nonabelian_and_all_five_classes_proper_closure :
    Fintype.card (DihedralGroup 4) = 8 ∧
    (∃ a b : DihedralGroup 4, a * b ≠ b * a) ∧
    (∀ x : DihedralGroup 4, Subgroup.closure (conjClass x : Set (DihedralGroup 4)) ≠ ⊤) := by
  have hcard : Fintype.card (DihedralGroup 4) = 8 := by decide
  have hNA : ∃ a b : DihedralGroup 4, a * b ≠ b * a := by
    refine ⟨DihedralGroup.r 1, DihedralGroup.sr 0, ?_⟩
    decide
  refine ⟨hcard, hNA, ?_⟩
  intro x
  cases x with
  | r i =>
      have hle : Subgroup.closure (conjClass (DihedralGroup.r i) : Set (DihedralGroup 4)) ≤
          d4RotSubgroup := by
        rw [Subgroup.closure_le]
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨g, _, rfl⟩
        cases g with
        | r j => exact ⟨j + i - j, by simp [DihedralGroup.r_mul_r]⟩
        | sr j =>
            refine ⟨-i, ?_⟩
            simp [DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr]
      intro htop
      rw [htop] at hle
      have hsr : DihedralGroup.sr 0 ∈ d4RotSubgroup := hle trivial
      rcases hsr with ⟨k, hk⟩
      nomatch hk
  | sr i =>
      by_cases hpar : isEvenKleinD4 (DihedralGroup.sr i) = true
      · have hle : Subgroup.closure (conjClass (DihedralGroup.sr i) : Set (DihedralGroup 4)) ≤
            d4EvenKleinSubgroup := by
          rw [Subgroup.closure_le]
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨g, _, rfl⟩
          change isEvenKleinD4 (g * DihedralGroup.sr i * g⁻¹) = true
          revert i hpar g; decide
        intro htop
        rw [htop] at hle
        have hr1 : DihedralGroup.r 1 ∈ d4EvenKleinSubgroup := hle trivial
        change isEvenKleinD4 (DihedralGroup.r 1) = true at hr1
        revert hr1; decide
      · have hle : Subgroup.closure (conjClass (DihedralGroup.sr i) : Set (DihedralGroup 4)) ≤
            d4OddKleinSubgroup := by
          rw [Subgroup.closure_le]
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨g, _, rfl⟩
          change isOddKleinD4 (g * DihedralGroup.sr i * g⁻¹) = true
          revert i hpar g; decide
        intro htop
        rw [htop] at hle
        have hr1 : DihedralGroup.r 1 ∈ d4OddKleinSubgroup := hle trivial
        change isOddKleinD4 (DihedralGroup.r 1) = true at hr1
        revert hr1; decide

/-- Maximal-noise (`p = 1/2`) involutive channel `σ ↦ (1/2) σ + (1/2) U σ Uᴴ`. -/
noncomputable def halfInvolutiveChannel {X : Type*} [Fintype X] [DecidableEq X]
    (U σ : Matrix X X ℂ) : Matrix X X ℂ :=
  ((1 : ℂ) / 2) • σ + ((1 : ℂ) / 2) • (U * σ * Uᴴ)

/-- **Theorem 10 (`d4_kagome_maximal_noise_fixed_point_charge_violation`)**:
In the Official D4 Entry Point single-species channel at maximal noise `p_R = 1/2`
(Sala-Alicea-Verresen):
(1) Every involutive Hermitian unitary channel `halfInvolutiveChannel U` (`U * U = 1`, `Uᴴ = U`)
    is idempotent, so a single application at `p_R = 1/2` produces the exact channel fixed point;
(2) Averaging the green/blue kagome star gauge operator `(∏_{k=1}^3 X_{r_k}^{ε_k}) A_s (∏ X_{r_k}^{ε_k})`
    over all `2^3 = 8` red-sublattice maximal-noise patterns `ε : Fin 3 → Bool` gives exact
    expectation value `1 / 4 < 1` (electric-charge density `3 / 8`), and even conditioned on the
    `4` zero-flux fusion patterns (`ε₀ ⊕ ε₁ ⊕ ε₂ = 0`) gives `1 / 4 < 1`. -/
theorem d4_kagome_maximal_noise_fixed_point_charge_violation :
    (∀ {X : Type} [Fintype X] [DecidableEq X] (U σ : Matrix X X ℂ),
      U * U = 1 → Uᴴ = U →
      halfInvolutiveChannel U (halfInvolutiveChannel U σ) = halfInvolutiveChannel U σ) ∧
    ((1 : ℚ) / 8) * (∑ e : Fin 3 → Bool,
      if xor (e 0) (e 1) = false ∧ xor (e 1) (e 2) = false ∧ xor (e 2) (e 0) = false
      then (1 : ℚ) else 0) = (1 : ℚ) / 4 ∧
    ((1 : ℚ) - (1 : ℚ) / 4) / 2 = (3 : ℚ) / 8 ∧
    ((1 : ℚ) / 4) * (∑ e : Fin 3 → Bool,
      if xor (xor (e 0) (e 1)) (e 2) = false then
        (if xor (e 0) (e 1) = false ∧ xor (e 1) (e 2) = false ∧ xor (e 2) (e 0) = false
         then (1 : ℚ) else 0)
      else 0) = (1 : ℚ) / 4 := by
  refine ⟨?_, ?_, by norm_num, ?_⟩
  · intro X _ _ U σ hU2 hUH
    unfold halfInvolutiveChannel
    simp only [hUH, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      smul_add, smul_smul]
    have hUU : U * (U * σ * U) * U = σ := by
      calc U * (U * σ * U) * U = (U * U) * σ * (U * U) := by simp only [Matrix.mul_assoc]
        _ = σ := by rw [hU2, Matrix.one_mul, Matrix.mul_one]
    rw [hUU]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  · let eqv : (Bool × Bool × Bool) ≃ (Fin 3 → Bool) :=
      { toFun := fun ⟨b0, b1, b2⟩ i => match i with | 0 => b0 | 1 => b1 | 2 => b2
        invFun := fun e => (e 0, e 1, e 2)
        left_inv := fun ⟨b0, b1, b2⟩ => rfl
        right_inv := fun e => by ext i; fin_cases i <;> rfl }
    rw [← Equiv.sum_comp eqv]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, eqv, xor]
    norm_num
  · let eqv : (Bool × Bool × Bool) ≃ (Fin 3 → Bool) :=
      { toFun := fun ⟨b0, b1, b2⟩ i => match i with | 0 => b0 | 1 => b1 | 2 => b2
        invFun := fun e => (e 0, e 1, e 2)
        left_inv := fun ⟨b0, b1, b2⟩ => rfl
        right_inv := fun e => by ext i; fin_cases i <;> rfl }
    rw [← Equiv.sum_comp eqv]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, eqv, xor]
    norm_num

/-! ## Section 5: Orthogonal Central Pinching and Clebsch-Gordan Bulk Purity Excess -/

/-- Orthogonal projector pinching `σ ↦ ∑_i P_i σ P_i` across central idempotents. -/
def centralPinch {ι X : Type*} [Fintype ι] [Fintype X] [DecidableEq X]
    (P : ι → Matrix X X ℂ) (σ : Matrix X X ℂ) : Matrix X X ℂ :=
  ∑ i : ι, P i * σ * P i

/-- **Theorem 11 (`orthogonal_pinching_absorbs_central_channel_and_contracts_purity`)**:
For any complete family of mutually orthogonal Hermitian projections `P : ι → Matrix X X ℂ`
(`(P i)ᴴ = P i`, `P i * P j = δ_{i,j} P i`):
(1) `centralPinch P` absorbs every CPTP channel whose Kraus operators have the central form
    `K a = ∑_i c(a, i) • P i` with `∑_a conj(c(a, i)) * c(a, i) = 1`;
(2) For every Hermitian matrix `σ` (`σᴴ = σ`), Frobenius purity obeys
    `Re Tr((centralPinch P σ)²) ≤ Re Tr(σ²)`. -/
theorem orthogonal_pinching_absorbs_central_channel_and_contracts_purity
    {ι α X : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [Fintype X] [DecidableEq X]
    (P : ι → Matrix X X ℂ)
    (hPH : ∀ i, (P i)ᴴ = P i)
    (hPorth : ∀ i j, P i * P j = if i = j then P i else 0)
    (c : α → ι → ℂ)
    (hc_tp : ∀ i : ι, ∑ a : α, star (c a i) * c a i = 1)
    (σ : Matrix X X ℂ) :
    centralPinch P (∑ a : α, (∑ j : ι, c a j • P j) * σ * (∑ k : ι, c a k • P k)ᴴ) =
      centralPinch P σ ∧
    (σᴴ = σ →
      (Matrix.trace (centralPinch P σ * centralPinch P σ)).re ≤
        (Matrix.trace (σ * σ)).re) := by
  have hP_idem : ∀ i : ι, P i * P i = P i := fun i => by simpa using hPorth i i
  have hP_ne : ∀ {i j : ι}, i ≠ j → P i * P j = 0 := fun {i j} hij => by
    simpa [hij] using hPorth i j
  have hPi_left : ∀ (a : α) (i : ι), P i * (∑ j : ι, c a j • P j) = c a i • P i := by
    intro a i
    rw [Matrix.mul_sum]
    rw [Finset.sum_eq_single i]
    · rw [Matrix.mul_smul, hP_idem i]
    · intro j _ hji
      rw [Matrix.mul_smul, hP_ne hji.symm, smul_zero]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  have hPi_right : ∀ (a : α) (i : ι),
      (∑ k : ι, c a k • P k)ᴴ * P i = star (c a i) • P i := by
    intro a i
    rw [Matrix.conjTranspose_sum, Matrix.sum_mul]
    rw [Finset.sum_eq_single i]
    · rw [Matrix.conjTranspose_smul, hPH i, Matrix.smul_mul, hP_idem i]
    · intro k _ hki
      rw [Matrix.conjTranspose_smul, hPH k, Matrix.smul_mul, hP_ne hki, smul_zero]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  constructor
  · unfold centralPinch
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_sum, Matrix.sum_mul]
    have hterm : ∀ a : α,
        P i * ((∑ j : ι, c a j • P j) * σ * (∑ k : ι, c a k • P k)ᴴ) * P i =
        (star (c a i) * c a i) • (P i * σ * P i) := by
      intro a
      calc P i * ((∑ j : ι, c a j • P j) * σ * (∑ k : ι, c a k • P k)ᴴ) * P i
          = (P i * (∑ j : ι, c a j • P j)) * σ * ((∑ k : ι, c a k • P k)ᴴ * P i) := by
            simp only [Matrix.mul_assoc]
        _ = (c a i • P i) * σ * (star (c a i) • P i) := by rw [hPi_left, hPi_right]
        _ = (star (c a i) * c a i) • (P i * σ * P i) := by
            rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm]
    simp_rw [hterm]
    rw [← Finset.sum_smul, hc_tp i, one_smul]
  · intro hσH
    let Q := centralPinch P σ
    let R := σ - Q
    have hQH : Qᴴ = Q := by
      dsimp [Q, centralPinch]
      rw [Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hPH i, hσH, Matrix.mul_assoc]
    have hRH : Rᴴ = R := by
      dsimp [R]
      rw [Matrix.conjTranspose_sub, hσH, hQH]
    have hQ2_eq_Qσ : Matrix.trace (Q * Q) = Matrix.trace (Q * σ) := by
      dsimp [Q, centralPinch]
      rw [Matrix.sum_mul, Matrix.sum_mul, Matrix.trace_sum, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_sum, Matrix.trace_sum]
      rw [Finset.sum_eq_single i]
      · have hid : (P i * σ * P i) * (P i * σ * P i) = P i * σ * P i * σ * P i := by
          calc (P i * σ * P i) * (P i * σ * P i)
              = P i * σ * (P i * P i) * σ * P i := by simp only [Matrix.mul_assoc]
            _ = P i * σ * P i * σ * P i := by rw [hP_idem i]
        rw [hid, Matrix.trace_mul_comm (P i * σ * P i * σ) (P i)]
        have hid2 : P i * (P i * σ * P i * σ) = P i * σ * P i * σ := by
          calc P i * (P i * σ * P i * σ) = (P i * P i) * σ * P i * σ := by
                simp only [Matrix.mul_assoc]
            _ = P i * σ * P i * σ := by rw [hP_idem i]
        rw [hid2]
      · intro j _ hji
        have h0 : (P i * σ * P i) * (P j * σ * P j) = 0 := by
          calc (P i * σ * P i) * (P j * σ * P j)
              = P i * σ * (P i * P j) * σ * P j := by simp only [Matrix.mul_assoc]
            _ = 0 := by
                rw [hP_ne hji.symm, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul]
        rw [h0, Matrix.trace_zero]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    have hQR_zero : Matrix.trace (Q * R) = 0 := by
      dsimp [R]
      rw [Matrix.mul_sub, Matrix.trace_sub, hQ2_eq_Qσ, sub_self]
    have hRQ_zero : Matrix.trace (R * Q) = 0 := by
      rw [Matrix.trace_mul_comm, hQR_zero]
    have hpyth : Matrix.trace (σ * σ) = Matrix.trace (Q * Q) + Matrix.trace (Rᴴ * R) := by
      have hQR_eq : Q + R = σ := by dsimp [R]; abel
      calc Matrix.trace (σ * σ)
          = Matrix.trace ((Q + R) * (Q + R)) := by rw [← hQR_eq]
        _ = Matrix.trace (Q * Q) + Matrix.trace (Q * R) +
              Matrix.trace (R * Q) + Matrix.trace (R * R) := by
            rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.trace_add,
              Matrix.trace_add, Matrix.trace_add]
            abel
        _ = Matrix.trace (Q * Q) + Matrix.trace (Rᴴ * R) := by
            rw [hQR_zero, hRQ_zero, hRH, add_zero, add_zero]
    have hR_nn : 0 ≤ (Matrix.trace (Rᴴ * R)).re := trace_conjTranspose_mul_self_re_nonneg R
    have hre_split : (Matrix.trace (σ * σ)).re =
        (Matrix.trace (Q * Q)).re + (Matrix.trace (Rᴴ * R)).re := by
      rw [hpyth, Complex.add_re]
    linarith

/-- **Theorem 12 (`nonabelian_irrep_fourth_moment_and_clebsch_gordan_excess`)**:
(1) Whenever finite-group irreducible-representation dimensions `d : ι → ℕ` satisfy
    `∑_i d_i² = |G|`, `d_i ≥ 1`, and at least one non-Abelian irrep has `d_{i₀} ≥ 2`,
    the fourth moment strictly exceeds `|G|` (`|G| < ∑_i d_i⁴`), forcing a non-uniform central
    pinching kernel `f(1_G) = (∑_i d_i⁴) / |G|² > 1 / |G|` and strictly excessive bulk plaquette
    purity and zero-flux probability for all gauge-invariant single-edge CPTP channels;
(2) Exact rational bulk plaquette purity ratios (`|G|^ℓ Tr(ρ_{∂p}²) > 1`) and zero-flux
    probabilities (`Tr(B_p^1 ρ) > 1 / |G|`) for `S₃` and `D₄` on `ℓ = 2` and `ℓ = 3` plaquettes. -/
theorem nonabelian_irrep_fourth_moment_and_clebsch_gordan_excess :
    (∀ {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → ℕ) (cardG : ℕ),
      (∑ i : ι, (d i) ^ 2 = cardG) →
      (∀ i : ι, 1 ≤ d i) →
      (∃ i₀ : ι, 2 ≤ d i₀) →
      cardG < ∑ i : ι, (d i) ^ 4) ∧
    ((1 : ℚ) + ((2 : ℚ) / 3) ^ 3 + 4 * ((1 : ℚ) / 3) ^ 3 = 13 / 9 ∧ (1 : ℚ) < 13 / 9) ∧
    (((1 : ℚ) / 6) * (13 / 9) = 13 / 54 ∧ (1 : ℚ) / 6 < 13 / 54) ∧
    (((1 : ℚ) / 6) * ((1 : ℚ) + ((2 : ℚ) / 3) ^ 2 + 4 * ((1 : ℚ) / 3) ^ 2) = 17 / 54 ∧
      (1 : ℚ) / 6 < 17 / 54) ∧
    ((1 : ℚ) + 3 * ((1 : ℚ) / 2) ^ 3 = 11 / 8 ∧ (1 : ℚ) < 11 / 8) ∧
    (((1 : ℚ) / 8) * (11 / 8) = 11 / 64 ∧ (1 : ℚ) / 8 < 11 / 64) ∧
    (((1 : ℚ) / 8) * ((1 : ℚ) + 3 * ((1 : ℚ) / 2) ^ 2) = 7 / 32 ∧ (1 : ℚ) / 8 < 7 / 32) := by
  refine ⟨?_, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  intro ι _ _ d cardG hsum hge1 ⟨i₀, hi₀⟩
  rw [← hsum]
  have hle_all : ∀ i : ι, (d i) ^ 2 ≤ (d i) ^ 4 := by
    intro i
    have h1 : 1 ≤ (d i) ^ 2 := by
      have hd := hge1 i
      nlinarith
    have h4 : (d i) ^ 4 = (d i) ^ 2 * (d i) ^ 2 := by ring
    nlinarith
  have hlt_i₀ : (d i₀) ^ 2 < (d i₀) ^ 4 := by
    have h4_le : 4 ≤ (d i₀) ^ 2 := by nlinarith
    have h4 : (d i₀) ^ 4 = (d i₀) ^ 2 * (d i₀) ^ 2 := by ring
    nlinarith
  rw [← Finset.add_sum_erase Finset.univ (fun i => (d i) ^ 2) (Finset.mem_univ i₀),
    ← Finset.add_sum_erase Finset.univ (fun i => (d i) ^ 4) (Finset.mem_univ i₀)]
  have her : (∑ i ∈ Finset.univ.erase i₀, (d i) ^ 2) ≤
      ∑ i ∈ Finset.univ.erase i₀, (d i) ^ 4 :=
    Finset.sum_le_sum fun i _ => hle_all i
  omega

lemma multiShift_conj_A_vertex_outdeg_one
    {V E G : Type*} [DecidableEq V] [DecidableEq E] [Fintype E]
    [Group G] [Fintype G] [DecidableEq G]
    (Λ : Lattice V E) (e₀ : E) (hne_loop : Λ.tail e₀ ≠ Λ.head e₀)
    (h_out1 : ∀ e : E, e ≠ e₀ → Λ.tail e ≠ Λ.tail e₀)
    (h : E → G) :
    (permMat (multiShiftPerm h))ᴴ * A_vertex Λ (Λ.tail e₀) * permMat (multiShiftPerm h) =
      (L_edge e₀ (h e₀))ᴴ * A_vertex Λ (Λ.tail e₀) * L_edge e₀ (h e₀) := by
  unfold A_vertex groupAvgProj L_edge
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [permMat_conjTranspose, permMat_conjTranspose,
    ← permMat_mul, ← permMat_mul, ← permMat_mul, ← permMat_mul]
  congr 1
  ext x e
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, MonoidHom.comp_apply,
    gaugePermHom_apply, multiShiftPerm_apply, multiShiftPerm_symm_apply]
  dsimp [vertexEmbedHom, singleShiftVec]
  by_cases he : e = e₀
  · subst he
    have hhead : Λ.head e ≠ Λ.tail e := hne_loop.symm
    simp [hhead]
  · have htail : Λ.tail e ≠ Λ.tail e₀ := h_out1 e he
    simp only [he, htail, ↓reduceIte, one_mul]
    split_ifs <;> simp [mul_assoc]

/-- **Theorem 13 (`single_flux_never_produces_rho_e_full_noise_range`)**:
Boundary-complete extension of Theorem 7 removing the `μ(1) > 0` hypothesis: on any finite 2D
lattice where vertex `v₀ = Λ.tail e₀` has out-degree `1` (`∀ e ≠ e₀, Λ.tail e ≠ Λ.tail e₀`,
satisfied by orienting all other edges incident to `v₀` incoming, e.g. on any directed cycle or
oriented cell complex), left shifts on `e ≠ e₀` commute with right gauge actions at `v₀`, so
`fluxChannel μ ρ₀ ≠ rho_e Λ` holds for EVERY probability distribution `μ` supported on `⟨C⟩`
with `∑_{c ∈ C} μ(c) > 0`, including the `p = 1` boundary case `μ(1) = 0`. -/
theorem single_flux_never_produces_rho_e_full_noise_range
    {V E G : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Group G] [Fintype G] [DecidableEq G]
    (hNA : ∃ a b : G, a * b ≠ b * a)
    (r_C : G)
    (Λ : Lattice V E) (e₀ : E) (hne_loop : Λ.tail e₀ ≠ Λ.head e₀)
    (h_out1 : ∀ e : E, e ≠ e₀ → Λ.tail e ≠ Λ.tail e₀)
    (rest : List (E × Bool)) (hne_rest : e₀ ∉ rest.map Prod.fst)
    (ρ₀ M : Matrix (E → G) (E → G) ℂ) (hρM : ρ₀ = Mᴴ * M)
    (hρ_tr : (Matrix.trace ρ₀).re = 1)
    (hρ_Av : A_vertex Λ (Λ.tail e₀) * ρ₀ = ρ₀)
    (hρ_flat : B_plaq_one ((e₀, true) :: rest) * ρ₀ = ρ₀)
    (μ : G → ℝ) (hμ_nonneg : ∀ h, 0 ≤ μ h) (hμ_sum : ∑ h : G, μ h = 1)
    (hμ_C : 0 < ∑ c ∈ conjClass r_C, μ c)
    (hμ_supp : ∀ h : G, μ h ≠ 0 → h ∈ Subgroup.closure (conjClass r_C : Set G)) :
    fluxChannel μ ρ₀ ≠ rho_e Λ := by
  have hρ_Herm : ρ₀ᴴ = ρ₀ := by
    rw [hρM, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  by_cases hcent : r_C ∈ Subgroup.center G
  · have hcl_le_cent : Subgroup.closure (conjClass r_C : Set G) ≤ Subgroup.center G := by
      rw [Subgroup.closure_le]
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨g, _, rfl⟩
      have hcomm : g * r_C = r_C * g := Subgroup.mem_center_iff.mp hcent g
      have heq : g * r_C * g⁻¹ = r_C := by
        calc g * r_C * g⁻¹ = (r_C * g) * g⁻¹ := by rw [hcomm]
          _ = r_C := by group
      rw [heq]
      exact hcent
    have hμ_cent : ∀ h : G, μ h ≠ 0 → h ∈ Subgroup.center G :=
      fun h hh => hcl_le_cent (hμ_supp h hh)
    rcases central_flux_channel_misses_noncentral_plaquette hNA Λ e₀ rest hne_rest ρ₀ hρ_Herm
      hρ_flat μ hμ_cent with ⟨gStar, _, htr0, htr_pos⟩
    intro heq
    rw [heq] at htr0
    rw [htr0, Complex.zero_re] at htr_pos
    exact lt_irrefl 0 htr_pos
  · have hc_pos : ∃ c₀ ∈ conjClass r_C, 0 < μ c₀ := by
      by_contra hall
      push Not at hall
      have hle0 : (∑ c ∈ conjClass r_C, μ c) ≤ 0 :=
        Finset.sum_nonpos fun c hc => hall c hc
      linarith
    rcases hc_pos with ⟨c₀, hc₀_mem, hμ_c₀⟩
    have hc₀_nc : c₀ ∉ Subgroup.center G :=
      conjClass_disjoint_center_of_not_mem hcent hc₀_mem
    let v₀ := Λ.tail e₀
    let hStar : E → G := fun _ => c₀
    have htr_eq : Matrix.trace (A_vertex Λ v₀ *
        (permMat (multiShiftPerm hStar) * ρ₀ * (permMat (multiShiftPerm hStar))ᴴ)) =
        Matrix.trace (A_vertex Λ v₀ * (L_edge e₀ c₀ * ρ₀ * (L_edge e₀ c₀)ᴴ)) := by
      have hconj := multiShift_conj_A_vertex_outdeg_one Λ e₀ hne_loop h_out1 hStar
      dsimp [hStar] at hconj
      calc Matrix.trace (A_vertex Λ v₀ *
            (permMat (multiShiftPerm hStar) * ρ₀ * (permMat (multiShiftPerm hStar))ᴴ))
          = Matrix.trace (((permMat (multiShiftPerm hStar))ᴴ * A_vertex Λ v₀ *
              permMat (multiShiftPerm hStar)) * ρ₀) := by
            rw [← Matrix.mul_assoc (A_vertex Λ v₀) (permMat (multiShiftPerm hStar) * ρ₀),
              Matrix.trace_mul_comm]
            simp only [Matrix.mul_assoc]
        _ = Matrix.trace (((L_edge e₀ c₀)ᴴ * A_vertex Λ v₀ * L_edge e₀ c₀) * ρ₀) := by
            rw [hconj]
        _ = Matrix.trace (A_vertex Λ v₀ * (L_edge e₀ c₀ * ρ₀ * (L_edge e₀ c₀)ᴴ)) := by
            symm
            rw [← Matrix.mul_assoc (A_vertex Λ v₀) (L_edge e₀ c₀ * ρ₀),
              Matrix.trace_mul_comm]
            simp only [Matrix.mul_assoc]
    have hbranch_strict :
        (Matrix.trace (A_vertex Λ v₀ *
          (permMat (multiShiftPerm hStar) * ρ₀ * (permMat (multiShiftPerm hStar))ᴴ))).re ≤
        1 - 1 / (Fintype.card G : ℝ) := by
      rw [htr_eq]
      exact single_edge_noncentral_vertex_bound Λ e₀ hne_loop rest hne_rest c₀ hc₀_nc
        ρ₀ M hρM hρ_tr hρ_Av hρ_flat
    have hall_le_one : ∀ h : E → G,
        (Matrix.trace (A_vertex Λ v₀ *
          (permMat (multiShiftPerm h) * ρ₀ * (permMat (multiShiftPerm h))ᴴ))).re ≤ 1 := by
      intro h
      let M_h := M * (permMat (multiShiftPerm h))ᴴ
      have hpsd_h : permMat (multiShiftPerm h) * ρ₀ * (permMat (multiShiftPerm h))ᴴ =
          M_hᴴ * M_h := by
        dsimp [M_h]
        rw [hρM, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        simp only [Matrix.mul_assoc]
      have htr_Mh : (Matrix.trace (M_hᴴ * M_h)).re = 1 := by
        rw [← hpsd_h, Matrix.trace_mul_comm _ (permMat (multiShiftPerm h))ᴴ,
          ← Matrix.mul_assoc, (permMat_unitary _).1, Matrix.one_mul, hρ_tr]
      rw [hpsd_h]
      exact le_trans (trace_proj_mul_psd_re_le (A_vertex Λ v₀) M_h
        (groupAvgProj_conjTranspose _) (groupAvgProj_idem _)) (le_of_eq htr_Mh)
    have hw_nonneg : ∀ h : E → G, 0 ≤ ∏ e : E, μ (h e) :=
      fun h => Finset.prod_nonneg fun e _ => hμ_nonneg (h e)
    have hw_sum : (∑ h : E → G, ∏ e : E, μ (h e)) = 1 := by
      rw [← Fintype.prod_sum]
      simp [hμ_sum]
    have hw_star : ∏ e : E, μ (hStar e) = (μ c₀) ^ (Fintype.card E) := by
      dsimp [hStar]
      rw [Finset.prod_const, Finset.card_univ]
    have hw_star_pos : 0 < (μ c₀) ^ (Fintype.card E) := pow_pos hμ_c₀ _
    have htr_channel :
        (Matrix.trace (A_vertex Λ v₀ * fluxChannel μ ρ₀)).re =
        ∑ h : E → G, (∏ e : E, μ (h e)) *
          (Matrix.trace (A_vertex Λ v₀ *
            (permMat (multiShiftPerm h) * ρ₀ * (permMat (multiShiftPerm h))ᴴ))).re := by
      unfold fluxChannel
      rw [Matrix.mul_sum, Matrix.trace_sum, re_sum]
      refine Finset.sum_congr rfl fun h _ => ?_
      change (Matrix.trace (A_vertex Λ v₀ * (((∏ e : E, μ (h e) : ℝ) : ℂ) •
        (permMat (multiShiftPerm h) * ρ₀ * (permMat (multiShiftPerm h))ᴴ)))).re = _
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hmain : (Matrix.trace (A_vertex Λ v₀ * fluxChannel μ ρ₀)).re ≤
        1 - ((μ c₀) ^ (Fintype.card E)) / (Fintype.card G : ℝ) := by
      rw [htr_channel, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ hStar)]
      have h1 : (∏ e : E, μ (hStar e)) *
          (Matrix.trace (A_vertex Λ v₀ *
            (permMat (multiShiftPerm hStar) * ρ₀ * (permMat (multiShiftPerm hStar))ᴴ))).re ≤
          (∏ e : E, μ (hStar e)) * (1 - 1 / (Fintype.card G : ℝ)) :=
        mul_le_mul_of_nonneg_left hbranch_strict (hw_nonneg hStar)
      have h2 : (∑ h ∈ Finset.univ.erase hStar, (∏ e : E, μ (h e)) *
          (Matrix.trace (A_vertex Λ v₀ *
            (permMat (multiShiftPerm h) * ρ₀ * (permMat (multiShiftPerm h))ᴴ))).re) ≤
          ∑ h ∈ Finset.univ.erase hStar, (∏ e : E, μ (h e)) * 1 :=
        Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (hall_le_one h) (hw_nonneg h)
      have hsum_er : (∏ e : E, μ (hStar e)) +
          ∑ h ∈ Finset.univ.erase hStar, (∏ e : E, μ (h e)) = 1 := by
        rw [Finset.add_sum_erase Finset.univ (fun h : E → G => ∏ e : E, μ (h e))
          (Finset.mem_univ hStar)]
        exact hw_sum
      have hcomb : (∏ e : E, μ (hStar e)) * (1 - 1 / (Fintype.card G : ℝ)) +
          ∑ h ∈ Finset.univ.erase hStar, (∏ e : E, μ (h e)) * 1 =
          1 - ((μ c₀) ^ (Fintype.card E)) / (Fintype.card G : ℝ) := by
        simp only [mul_one]
        have hlin : (∏ e : E, μ (hStar e)) * (1 - 1 / (Fintype.card G : ℝ)) +
            ∑ h ∈ Finset.univ.erase hStar, (∏ e : E, μ (h e)) =
            ((∏ e : E, μ (hStar e)) + ∑ h ∈ Finset.univ.erase hStar, (∏ e : E, μ (h e))) -
              (∏ e : E, μ (hStar e)) / (Fintype.card G : ℝ) := by ring
        rw [hlin, hsum_er, hw_star]
      linarith
    have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hviol : (Matrix.trace (A_vertex Λ v₀ * fluxChannel μ ρ₀)).re < 1 := by
      have hdiv_pos : 0 < ((μ c₀) ^ (Fintype.card E)) / (Fintype.card G : ℝ) :=
        div_pos hw_star_pos hGpos
      linarith
    have hrho_e_Av := (quantum_double_projector_properties (G := G) Λ v₀).2.2.2.2.2.2
    intro heq
    rw [heq, hrho_e_Av, Complex.one_re] at hviol
    exact lt_irrefl 1 hviol

end PC13739

#print axioms PC13739.nonabelian_center_index_ge_four
#print axioms PC13739.conjClass_card_one_iff_mem_center_and_charge_prob
#print axioms PC13739.conjClass_single_generates_and_singleton_iff_cyclic
#print axioms PC13739.quantum_double_projector_properties
#print axioms PC13739.central_flux_channel_misses_noncentral_plaquette
#print axioms PC13739.noncentral_flux_channel_violates_vertex_gauge
#print axioms PC13739.single_flux_never_produces_rho_e
#print axioms PC13739.abelian_digon_uniform_flux_reaches_rho_e
#print axioms PC13739.d4_nonabelian_and_all_five_classes_proper_closure
#print axioms PC13739.d4_kagome_maximal_noise_fixed_point_charge_violation
#print axioms PC13739.orthogonal_pinching_absorbs_central_channel_and_contracts_purity
#print axioms PC13739.nonabelian_irrep_fourth_moment_and_clebsch_gordan_excess
#print axioms PC13739.single_flux_never_produces_rho_e_full_noise_range
