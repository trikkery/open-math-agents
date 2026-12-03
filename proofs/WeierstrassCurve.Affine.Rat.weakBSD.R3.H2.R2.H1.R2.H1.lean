import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R2

/-!
# Torsion of infinitely two-divisible rational points

Copyright (c) 2026 Michael Stoll and Mathlib contributors. Released under Apache 2.0.
The affine doubling formula and the finite-fiber argument below are adapted from the
incumbent proof by @joaonevess, which uses the Mathlib backports by @nijv and @palvimaki.
-/

namespace WeierstrassCurve.Affine

open Height

variable {W : Affine ℚ}

private lemma four_cubic_eq_square {x y : ℚ} (h : W.Equation x y) :
    4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ = (2 * y + W.a₁ * x + W.a₃) ^ 2 := by
  have Heq := (W.equation_iff x y).mp h
  simp only [b₂, b₄, b₆]
  linear_combination -4 * Heq

private lemma four_cubic_eq_zero_iff {x y : ℚ} (h : W.Equation x y) :
    4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ = 0 ↔ y = W.negY x y := by
  rw [four_cubic_eq_square h, sq_eq_zero_iff, negY]
  grind only

private lemma double_x_formula {x y : ℚ} (h : W.Equation x y) (hn : y ≠ W.negY x y) :
    W.addX x x (W.slope x x y y) =
      (x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈) /
        (4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆) := by
  have aux {a b c : ℚ} (h : a ≠ 0) : a ^ 2 * (b * (c / a)) = a * b * c := by field
  have hn' := (four_cubic_eq_zero_iff h).not.mpr hn
  refine mul_left_cancel₀ hn' ?_
  have hn'' : 2 * y + W.a₁ * x + W.a₃ ≠ 0 := by
    rw [four_cubic_eq_square h] at hn'
    grind
  rw [mul_div_cancel₀ _ hn', addX, sub_sub, sub_sub, mul_sub, mul_add]
  simp only [slope, ↓reduceIte, hn]
  rw [negY, show y - (-y - W.a₁ * x - W.a₃) = 2 * y + W.a₁ * x + W.a₃ by ring, div_pow]
  nth_rewrite 1 2 [four_cubic_eq_square h]
  rw [mul_div_cancel₀ _ <| pow_ne_zero 2 hn'', aux hn'', b₂, b₄, b₆, b₈]
  linear_combination -W.a₁ ^ 2 * (W.equation_iff x y).mp h

private lemma finite_xRep_fiber (x : ℚ) : {P : W.Point | P.xRep = ![x, 1]}.Finite := by
  rcases Set.eq_empty_or_nonempty {P : W.Point | P.xRep = ![x, 1]} with h | h
  · exact h ▸ Set.finite_empty
  choose Q hQ using h
  simp only [Set.mem_ofPred_eq] at hQ
  rw [show {P | P.xRep = ![x, 1]} = {Q, -Q} by ext : 1; simp [← hQ, Point.xRep_eq_xRep_iff]]
  simp

private lemma finite_x_fiber (x : ℚ) : {P : W.Point | P.xRep 0 = x}.Finite := by
  have : {P : W.Point | P.xRep 0 = x} ⊆ {P | P.xRep = ![x, 1]} ∪ {0} := by
    intro P hP
    match P with
    | 0 => simp
    | .some x' y h => simp_all [Point.xRep_some]
  exact (finite_xRep_fiber x).union (Set.finite_singleton 0) |>.subset this

namespace Point

open Nat in
private lemma diagonal_first (P : W.Point) :
    sym2x P P = (addSubMap W · |>.eval <| sym2x P 0) := by
  match P with
  | 0 => ext i : 1; fin_cases i <;> simp [addSubMap]
  | some .. => ext i : 1; fin_cases i <;> simp [pow_two, two_mul, addSubMap]

private theorem diagonal_double [W.IsElliptic] (P : W.Point) :
    ∃ t : ℚ, t ≠ 0 ∧ t • sym2x (P + P) 0 = (addSubMap W · |>.eval <| sym2x P P) := by
  match P with
  | 0 => exact ⟨1, one_ne_zero, by ext i : 1; fin_cases i <;> simp [addSubMap]⟩
  | some x y h =>
    have hdiag : (addSubMap W · |>.eval <| sym2x (some x y h) (some x y h)) =
        ![x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈,
          4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆, 0] := by
      ext i : 1
      fin_cases i <;> simp [addSubMap] <;> ring
    by_cases H : y = W.negY x y
    · have hd := (four_cubic_eq_zero_iff h.1).mpr H
      have hn := W.addSubMap_ne_zero ((some x y h).sym2x_ne_zero (some x y h))
      rw [hdiag, hd] at hn ⊢
      rw [add_self_of_Y_eq H, sym2x_zero_zero]
      refine ⟨x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈, fun hz ↦ hn (by simp [hz]), ?_⟩
      simp
    · have hd := (four_cubic_eq_zero_iff h.1).not.mpr H
      rw [hdiag, add_self_of_Y_ne H, sym2x_some_zero, double_x_formula h.1 H]
      exact ⟨_, hd, by simp [mul_div_cancel₀ _ hd]⟩

private noncomputable def diagonalHeight (P : W.Point) : ℝ := logHeight (P.sym2x 0)

private theorem northcott_diagonalHeight (B : ℝ) :
    {P : W.Point | diagonalHeight P ≤ B}.Finite := by
  have hx (P : W.Point) : diagonalHeight P = logHeight₁ (P.xRep 0) := by
    cases P with
    | zero =>
      rw [diagonalHeight, show (Point.zero : W.Point) = 0 from rfl, sym2x_zero_zero, xRep_zero]
      simp
    | some _ _ h => simpa [diagonalHeight] using (logHeight₁_eq_logHeight _).symm
  simp_rw [hx]
  have hf : Filter.TendstoCofinite fun P : W.Point ↦ P.xRep 0 :=
    (Filter.tendstoCofinite_iff_finite_preimage_singleton _).mpr finite_x_fiber
  exact (Northcott.comp_of_finite_fibers (h' := logHeight₁ (K := ℚ))
    (h := fun P : W.Point ↦ P.xRep 0)).finite_le B

/-- The quadratic add/subtract map takes (P,0) to (P,P), then to (2P,0). -/
private theorem four_mul_diagonalHeight_le [W.IsElliptic] :
    ∃ C : ℝ, ∀ P : W.Point, 4 * diagonalHeight P ≤ diagonalHeight ((2 : ℕ) • P) + C := by
  obtain ⟨C, hC⟩ := W.abs_logHeight_addSubMap_sub_two_mul_logHeight_le
  refine ⟨3 * C, fun P ↦ ?_⟩
  have h₁ := (abs_le.mp (hC (P.sym2x 0))).1
  have h₂ := (abs_le.mp (hC (P.sym2x P))).1
  obtain ⟨t, ht, heq⟩ := diagonal_double P
  rw [← diagonal_first P] at h₁
  rw [← heq, logHeight_smul_eq_logHeight _ ht] at h₂
  change 4 * logHeight (P.sym2x 0) ≤ logHeight (((2 : ℕ) • P).sym2x 0) + 3 * C
  rw [two_nsmul]
  linarith

end Point

end WeierstrassCurve.Affine

namespace HeightDescent

theorem torsion_of_dyadically_divisible {G : Type*} [AddCommGroup G]
    (h : G → ℝ) (hfinite : ∀ B : ℝ, {Q : G | h Q ≤ B}.Finite)
    (C : ℝ) (hdouble : ∀ Q : G, 4 * h Q ≤ h ((2 : ℕ) • Q) + C)
    (P : G) (hP : ∀ n : ℕ, ∃ Q : G, (2 : ℕ)^n • Q = P) :
    IsOfFinAddOrder P := by
  classical
  let B := max (h P) (C / 3)
  have hCB : C / 3 ≤ B := le_max_right _ _
  have hstep (Q : G) (hQ : B < h Q) : B < h ((2 : ℕ) • Q) := by
    linarith [hdouble Q]
  have hiter (n : ℕ) (Q : G) (hQ : B < h Q) : B < h ((2 : ℕ)^n • Q) := by
    induction n with
    | zero => simpa using hQ
    | succ n ih => simpa only [pow_succ', mul_smul] using hstep _ ih
  let S := {Q : G | h Q ≤ B}
  have : Finite S := (hfinite B).to_subtype
  choose Q heq using hP
  have hb (n : ℕ) : Q n ∈ S := by
    change h (Q n) ≤ B
    by_contra! hn
    have hn' := hiter n (Q n) hn
    rw [heq] at hn'
    exact (not_lt_of_ge (le_max_left _ _)) hn'
  let f : ℕ → S := fun n ↦ ⟨Q n, hb n⟩
  obtain ⟨a, b, hab, hf⟩ := Finite.exists_ne_map_eq_of_infinite f
  have hQ : Q a = Q b := congrArg Subtype.val hf
  have ht : IsOfFinAddOrder (Q a) := by
    by_contra hn
    have hmul := injective_nsmul_iff_not_isOfFinAddOrder.mpr hn
    have he : (2 : ℕ)^a • Q a = (2 : ℕ)^b • Q a := by
      calc
        _ = P := heq a
        _ = (2 : ℕ)^b • Q b := (heq b).symm
        _ = _ := by rw [hQ]
    exact hab ((Nat.pow_right_injective (by decide : 2 ≤ 2)) (hmul he))
  rw [← heq a]
  exact ht.nsmul

end HeightDescent

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R2.H1 := by
  intro E _ P hP
  obtain ⟨C, hC⟩ := WeierstrassCurve.Affine.Point.four_mul_diagonalHeight_le (W := E)
  exact HeightDescent.torsion_of_dyadically_divisible _
    WeierstrassCurve.Affine.Point.northcott_diagonalHeight C hC P hP
