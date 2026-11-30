import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H1_R3
import Mathlib

/-!
# The Mellin transform and right-strip decay of the degree-one theta series

The proof below applies to a number field of any degree when the kernel is
the single exponential in this step. Continuity follows by local uniform
comparison with the absolute Dirichlet series at 3. The Gamma integral
and termwise Mellin transformation identify the transform on Re(s)=3.
Applying the Gamma recurrence twice gives quadratic decay uniformly on any
bounded right strip, while absolute convergence bounds the Dirichlet factor.

The elementary convergence input uses local point counts and Euler-product
estimates, with source credits to @yhay81, @alex036 and @carterleffen (#4069). The three generic Mellin interchange
lemmas adapt @timlantin's accepted proof in #143524,
crediting @theopavlove for the scaled-kernel formulation. The specialization
to the exponential and the continuity and strip arguments are supplied here.
-/

/-
## Absolute convergence beyond 2 from elementary point counts

At every finite place of norm q the elementary point count gives the
local coefficient estimate (m+1) q^m. Bounding m+1 by 2^m gives a geometric
majorant with ratio 2 q^(1-Re(s)); its Euler product converges for Re(s)>2
by absolute convergence of the Dedekind zeta function on Re(s)>1.
The ideal norm identities and weighted product estimates are adapted from
@carterleffen (#4069) and @trikkery (#144656); the local recurrence uses
@yhay81 and @alex036, as credited below. The original license is retained.
-/
/- ===== begin EllipticCurves/Mathlib/Basic.lean and
EllipticCurves/Mathlib/AdicCompletionExtension.lean (EllipticCurves @ c4c72f486112),
three declarations ===== -/
section

open IsDedekindDomain WithZero

namespace IsDedekindDomain.HeightOneSpectrum

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- The maximal ideal of the ring of integers of the completion of `K` at `v` contracts
to `v` itself. -/
theorem comap_maximalIdeal_adicCompletionIntegers (v : HeightOneSpectrum R) :
    (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K)).comap
      (algebraMap R (v.adicCompletionIntegers K)) = v.asIdeal := by
  ext x
  rw [Ideal.mem_comap, ← valuation_lt_one_iff_mem (K := K)]
  refine (Valuation.mem_maximalIdeal_iff (v := (Valued.v : Valuation (v.adicCompletion K)
    (WithZero (Multiplicative ℤ))))).trans ?_
  rw [show ((algebraMap R (v.adicCompletionIntegers K) x : v.adicCompletionIntegers K) :
    v.adicCompletion K) = ((algebraMap R K x : K) : v.adicCompletion K) from rfl,
    valuedAdicCompletion_eq_valuation']

variable (v : HeightOneSpectrum R)

/-- Any element of the ring of integers of the completion is congruent to an element of `R`
modulo the maximal ideal. -/
theorem exists_valued_sub_lt_one (x : v.adicCompletionIntegers K) :
    ∃ a : R, Valued.v ((x : v.adicCompletion K) - algebraMap R (v.adicCompletion K) a) < 1 := by
  -- approximate by an element of `K` first
  have hball : {y | Valued.v (y - (x : v.adicCompletion K)) < 1} ∈
      nhds (x : v.adicCompletion K) := by
    rw [Valued.mem_nhds]
    exact ⟨1, fun y hy ↦ by simpa using hy⟩
  obtain ⟨w, hwball, z, rfl⟩ :=
    mem_closure_iff_nhds.mp (denseRange_algebraMap (K := K) v _) _ hball
  rw [Set.mem_ofPred_eq] at hwball
  -- the approximating element is integral at `v`
  have hz1 : v.valuation K z ≤ 1 := by
    rw [show v.valuation K z = Valued.v (algebraMap K (v.adicCompletion K) z) from
      (v.valuedAdicCompletion_eq_valuation' z).symm]
    calc Valued.v (algebraMap K (v.adicCompletion K) z)
        = Valued.v (algebraMap K (v.adicCompletion K) z - (x : v.adicCompletion K)
            + (x : v.adicCompletion K)) := by ring_nf
      _ ≤ max (Valued.v (algebraMap K (v.adicCompletion K) z - (x : v.adicCompletion K)))
            (Valued.v (x : v.adicCompletion K)) := Valuation.map_add _ _ _
      _ ≤ 1 := max_le hwball.le x.2
  -- approximate the element of `K` by an element of `R`
  obtain ⟨a, ha⟩ := v.exists_valuation_sub_lt_of_integer hz1 1
  refine ⟨a, ?_⟩
  have ha' : Valued.v (algebraMap K (v.adicCompletion K) z -
      algebraMap R (v.adicCompletion K) a) < 1 := by
    rw [IsScalarTower.algebraMap_apply R K (v.adicCompletion K), ← map_sub,
      show Valued.v (algebraMap K (v.adicCompletion K) (z - algebraMap R K a)) =
        v.valuation K (z - algebraMap R K a) from v.valuedAdicCompletion_eq_valuation' _,
      Valuation.map_sub_swap]
    simpa using ha
  calc Valued.v ((x : v.adicCompletion K) - algebraMap R (v.adicCompletion K) a)
      = Valued.v (((x : v.adicCompletion K) - algebraMap K (v.adicCompletion K) z)
          + (algebraMap K (v.adicCompletion K) z - algebraMap R (v.adicCompletion K) a)) := by
        ring_nf
    _ ≤ max _ _ := Valuation.map_add _ _ _
    _ < 1 := max_lt (by rwa [Valuation.map_sub_swap] at hwball) ha'

/-- The residue field of `v` maps isomorphically onto the residue field of the ring of
integers of the completion at `v`. -/
noncomputable def residueFieldEquivAdicCompletionIntegers :
    (R ⧸ v.asIdeal) ≃+*
      (v.adicCompletionIntegers K ⧸ IsLocalRing.maximalIdeal (v.adicCompletionIntegers K)) := by
  refine RingEquiv.ofBijective (Ideal.quotientMap (IsLocalRing.maximalIdeal _)
    (algebraMap R (v.adicCompletionIntegers K))
    (le_of_eq (v.comap_maximalIdeal_adicCompletionIntegers (K := K)).symm)) ⟨?_, ?_⟩
  · exact Ideal.quotientMap_injective'
      (le_of_eq (v.comap_maximalIdeal_adicCompletionIntegers (K := K)))
  · intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨a, ha⟩ := v.exists_valued_sub_lt_one (K := K) x
    refine ⟨Ideal.Quotient.mk _ a, ?_⟩
    rw [Ideal.quotientMap_mk]
    refine (Ideal.Quotient.eq).mpr ?_
    refine (Valuation.mem_maximalIdeal_iff (v := (Valued.v : Valuation (v.adicCompletion K)
      ℤᵐ⁰))).mpr ?_
    rw [show ((algebraMap R (v.adicCompletionIntegers K) a - x : v.adicCompletionIntegers K) :
      v.adicCompletion K) = algebraMap R (v.adicCompletion K) a - (x : v.adicCompletion K)
      from rfl, Valuation.map_sub_swap]
    exact ha

end IsDedekindDomain.HeightOneSpectrum

end
/- ===== end EllipticCurves/Mathlib ===== -/

/- ===== begin BSD/IdealNorms.lean (local library) ===== -/
section

/- # Prime norms and absolute convergence of norm weights -/

namespace BSDResearch

open Filter NumberField IsDedekindDomain
open scoped Topology

variable {K : Type*} [Field K] [NumberField K]

/-- The cardinality in Mathlib's local Euler factors is the absolute ideal norm. -/
theorem local_card_eq_norm (v : HeightOneSpectrum (𝓞 K)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) = v.asIdeal.absNorm :=
  Nat.card_congr (v.residueFieldEquivAdicCompletionIntegers (K := K)).symm.toEquiv

theorem local_card_northcott : Northcott (fun v : HeightOneSpectrum (𝓞 K) ↦
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K))) := by
  simp only [local_card_eq_norm]
  exact ⟨fun n ↦ (Ideal.finite_setOfPred_absNorm_le n).preimage
    (fun _ _ _ _ h ↦ HeightOneSpectrum.ext h)⟩

/-- The Dedekind zeta residue implies convergence of the defining ideal series
at every real exponent greater than one. -/
theorem ideal_norm_summable (t : ℝ) (ht : 1 < t) :
    Summable (fun I : Ideal (𝓞 K) ↦ ((I.absNorm : ℝ) ^ t)⁻¹) := by
  classical
  let A (n : ℕ) : ℂ := Nat.card {I : Ideal (𝓞 K) // I.absNorm = n}
  have hn : ∀ᶠ x : ℝ in 𝓝[>] 1, ((x : ℂ) - 1) * dedekindZeta K x ≠ 0 :=
    (tendsto_sub_one_mul_dedekindZeta_nhdsGT K).eventually_ne
      (by exact_mod_cast dedekindZeta_residue_ne_zero K)
  obtain ⟨x, hx, hxt⟩ := (hn.and ((eventually_lt_nhds ht).filter_mono nhdsWithin_le_nhds)).exists
  have hxS : LSeriesSummable A x := by
    by_contra h
    exact hx (mul_eq_zero_of_right _ (LSeries.eq_zero_of_not_LSeriesSummable A x h))
  have htS : LSeriesSummable A t := hxS.of_re_le_re hxt.le
  have hnorm := (summable_norm_iff.mpr htS)
  let F (I : Ideal (𝓞 K)) := ((I.absNorm : ℝ) ^ t)⁻¹
  apply (summable_partition (f := F) (s := fun n : ℕ ↦ {I | I.absNorm = n})
    (fun I ↦ by dsimp [F]; positivity)
    (fun I ↦ ⟨I.absNorm, rfl, fun _ h ↦ h.symm⟩)).mpr
  have hfin (n : ℕ) : Finite {I : Ideal (𝓞 K) // I.absNorm = n} :=
    Ideal.finite_setOfPred_absNorm_eq n
  constructor
  · intro n
    let _ := @Fintype.ofFinite _ (hfin n)
    change Summable (fun i : {I : Ideal (𝓞 K) // I.absNorm = n} ↦ F i.val)
    exact (hasSum_fintype _).summable
  · apply hnorm.congr
    intro n
    let _ := @Fintype.ofFinite _ (hfin n)
    change ‖LSeries.term A (t : ℂ) n‖ = ∑' (i : {I : Ideal (𝓞 K) // I.absNorm = n}), F i.val
    rw [LSeries.norm_term_eq]
    have he (i : {I : Ideal (𝓞 K) // I.absNorm = n}) : F i.val = ((n : ℝ) ^ t)⁻¹ :=
      congrArg (fun a : ℕ ↦ ((a : ℝ) ^ t)⁻¹) i.property
    simp only [he, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    by_cases h : n = 0
    · simp [h, Real.zero_rpow (by linarith : t ≠ 0)]
    · simp [h, A, div_eq_mul_inv]

theorem prime_norm_summable (t : ℝ) (ht : 1 < t) :
    Summable (fun v : HeightOneSpectrum (𝓞 K) ↦ ((v.asIdeal.absNorm : ℝ) ^ t)⁻¹) :=
  (ideal_norm_summable (K := K) t ht).comp_injective (fun _ _ h ↦ HeightOneSpectrum.ext h)

end BSDResearch

end
/- ===== end BSD/IdealNorms.lean ===== -/

/-
The coarse coefficient bound at all finite places is adapted from
@yhay81 and @alex036 (Apache 2.0), who proved the rational case using these
recurrence and point-count lemmas. Source: HasseWeil.exists_hasAnalyticContinuation_rat.R1.H1,
upstream PR #31794, adapted in WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H1.
-/
namespace BSDTrivialLocal

open Polynomial Finset BigOperators
open scoped Classical

private lemma coeff_invOfUnit_one (k : ℕ) :
    |((PowerSeries.coeff k (PowerSeries.invOfUnit (1 : PowerSeries ℤ) 1) : ℤ) : ℝ)| ≤ 1 := by
  have hmul : (1 : PowerSeries ℤ) * PowerSeries.invOfUnit (1 : PowerSeries ℤ) 1 = 1 :=
    PowerSeries.mul_invOfUnit (1 : PowerSeries ℤ) 1 (by simp)
  rw [one_mul] at hmul
  rw [hmul]
  cases k with
  | zero => simp
  | succ m => simp

private lemma coeff_invOfUnit_one_sub_X (k : ℕ) :
    PowerSeries.coeff k (PowerSeries.invOfUnit (1 - PowerSeries.X : PowerSeries ℤ) 1) = 1 := by
  set g := PowerSeries.invOfUnit (1 - PowerSeries.X : PowerSeries ℤ) 1
  have hmul : (1 - PowerSeries.X : PowerSeries ℤ) * g = 1 :=
    PowerSeries.mul_invOfUnit _ 1 (by simp)
  induction k with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    exact PowerSeries.constantCoeff_invOfUnit _ 1
  | succ m ih =>
    have hc := congrArg (PowerSeries.coeff (m + 1)) hmul
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one] at hc
    simp only [Nat.succ_ne_zero, ↓reduceIte] at hc
    omega

private lemma coeff_invOfUnit_one_add_X (k : ℕ) :
    PowerSeries.coeff k (PowerSeries.invOfUnit (1 + PowerSeries.X : PowerSeries ℤ) 1) = (-1 : ℤ) ^ k := by
  set g := PowerSeries.invOfUnit (1 + PowerSeries.X : PowerSeries ℤ) 1
  have hmul : (1 + PowerSeries.X : PowerSeries ℤ) * g = 1 :=
    PowerSeries.mul_invOfUnit _ 1 (by simp)
  induction k with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    exact PowerSeries.constantCoeff_invOfUnit _ 1
  | succ m ih =>
    have hc := congrArg (PowerSeries.coeff (m + 1)) hmul
    rw [add_mul, one_mul, map_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one] at hc
    simp only [Nat.succ_ne_zero, ↓reduceIte] at hc
    rw [ih] at hc
    rw [pow_succ]
    linarith

private lemma coeff_invOfUnit_quad_rec (a q : ℤ) :
    let φ : PowerSeries ℤ := ((1 - C a * X + C q * X ^ 2 : ℤ[X]) : PowerSeries ℤ)
    let g := PowerSeries.invOfUnit φ 1
    PowerSeries.coeff 0 g = 1 ∧
    PowerSeries.coeff 1 g = a ∧
    ∀ k : ℕ, PowerSeries.coeff (k + 2) g =
      a * PowerSeries.coeff (k + 1) g - q * PowerSeries.coeff k g := by
  intro φ g
  have hφ : φ = 1 - PowerSeries.C a * PowerSeries.X + PowerSeries.C q * PowerSeries.X ^ 2 := by
    dsimp only [φ]
    rw [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_mul,
      Polynomial.coe_pow, Polynomial.coe_C, Polynomial.coe_C]
    simp
  have hconst : PowerSeries.constantCoeff φ = 1 := by
    rw [hφ]; simp
  have hmul : φ * g = 1 := PowerSeries.mul_invOfUnit φ 1 hconst
  have hg0 : PowerSeries.coeff 0 g = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    exact PowerSeries.constantCoeff_invOfUnit φ 1
  have hX2 : ∀ n : ℕ, PowerSeries.coeff (n + 2) (PowerSeries.X ^ 2 * g) = PowerSeries.coeff n g := by
    intro n
    rw [pow_two, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul]
  have hX2_1 : PowerSeries.coeff 1 (PowerSeries.X ^ 2 * g) = 0 := by
    rw [pow_two, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_X_mul]
  have hg1 : PowerSeries.coeff 1 g = a := by
    have hc := congrArg (PowerSeries.coeff 1) hmul
    rw [hφ, add_mul, sub_mul, one_mul, mul_assoc, mul_assoc, map_add, map_sub,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, hX2_1,
      PowerSeries.coeff_one] at hc
    simp only [Nat.one_ne_zero, ↓reduceIte, mul_zero, add_zero, hg0, mul_one] at hc
    omega
  refine ⟨hg0, hg1, fun k => ?_⟩
  have hc := congrArg (PowerSeries.coeff (k + 2)) hmul
  rw [hφ, add_mul, sub_mul, one_mul, mul_assoc, mul_assoc, map_add, map_sub,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, hX2 k,
    PowerSeries.coeff_one] at hc
  simp only [show k + 2 ≠ 0 by omega, ↓reduceIte] at hc
  linarith

private lemma quad_seq_eq_sum_roots {u : ℕ → ℤ} {a q : ℤ} {α β : ℂ}
    (hu0 : u 0 = 1) (hu1 : u 1 = a) (hrec : ∀ k, u (k + 2) = a * u (k + 1) - q * u k)
    (hsum : α + β = (a : ℂ)) (hprod : α * β = (q : ℂ)) :
    ∀ k : ℕ, (u k : ℂ) = ∑ j ∈ Finset.range (k + 1), α ^ j * β ^ (k - j) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [hu0]
    | 1 =>
      rw [hu1, Finset.sum_range_succ, Finset.sum_range_one]
      simp [← hsum, add_comm]
    | m + 2 =>
      have hm1 := ih (m + 1) (by omega)
      have hm0 := ih m (by omega)
      have hcast : (u (m + 2) : ℂ) = (a : ℂ) * (u (m + 1) : ℂ) - (q : ℂ) * (u m : ℂ) := by
        exact_mod_cast hrec m
      rw [hcast, hm1, hm0, ← hsum, ← hprod]
      have h1 : α * ∑ j ∈ Finset.range (m + 2), α ^ j * β ^ (m + 1 - j) =
          ∑ j ∈ Finset.range (m + 2), α ^ (j + 1) * β ^ (m + 1 - j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [pow_succ]; ring
      have h2 : β * ∑ j ∈ Finset.range (m + 2), α ^ j * β ^ (m + 1 - j) =
          β ^ (m + 2) + α * β * ∑ j ∈ Finset.range (m + 1), α ^ j * β ^ (m - j) := by
        rw [Finset.sum_range_succ', mul_add, Finset.mul_sum]
        simp only [pow_zero, one_mul, Nat.sub_zero]
        rw [add_comm]
        congr 1
        · rw [pow_succ]; ring
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hsub : m + 1 - (j + 1) = m - j := by omega
          rw [hsub, pow_succ]; ring
      have h3 : ∑ j ∈ Finset.range (m + 3), α ^ j * β ^ (m + 2 - j) =
          β ^ (m + 2) + ∑ j ∈ Finset.range (m + 2), α ^ (j + 1) * β ^ (m + 1 - j) := by
        rw [Finset.sum_range_succ']
        simp only [pow_zero, one_mul, Nat.sub_zero]
        rw [add_comm]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        have hsub : m + 2 - (j + 1) = m + 1 - j := by omega
        rw [hsub]
      rw [add_mul, h1, h2, h3]
      ring

private lemma quad_seq_bound_trivial {u : ℕ → ℤ} {a : ℤ} {p : ℕ}
    (hp : 1 ≤ p) (ha : |a| ≤ (p : ℤ))
    (hu0 : u 0 = 1) (hu1 : u 1 = a) (hrec : ∀ k, u (k + 2) = a * u (k + 1) - (p : ℤ) * u k)
    (k : ℕ) :
    |(u k : ℝ)| ≤ ((k + 1 : ℕ) : ℝ) * (p : ℝ) ^ k := by
  have hpR : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have haR : |(a : ℝ)| ≤ (p : ℝ) := by exact_mod_cast ha
  have hex : ∃ α β : ℂ, α + β = (a : ℂ) ∧ α * β = ((p : ℤ) : ℂ) ∧
      ‖α‖ ≤ (p : ℝ) ∧ ‖β‖ ≤ (p : ℝ) := by
    by_cases hdisc : (a : ℝ) ^ 2 ≤ 4 * (p : ℝ)
    · let d : ℝ := Real.sqrt (4 * (p : ℝ) - (a : ℝ) ^ 2)
      have hd_sq : d ^ 2 = 4 * (p : ℝ) - (a : ℝ) ^ 2 := Real.sq_sqrt (by linarith)
      let α : ℂ := ((a : ℝ) / 2 : ℝ) + Complex.I * ((d / 2 : ℝ) : ℂ)
      let β : ℂ := ((a : ℝ) / 2 : ℝ) - Complex.I * ((d / 2 : ℝ) : ℂ)
      have hα_re : α.re = (a : ℝ) / 2 := by simp [α]
      have hα_im : α.im = d / 2 := by simp [α]
      have hβ_re : β.re = (a : ℝ) / 2 := by simp [β]
      have hβ_im : β.im = -(d / 2) := by simp [β]
      have hnorm_sq : ‖α‖ ^ 2 = (p : ℝ) := by
        rw [Complex.sq_norm, Complex.normSq_apply, hα_re, hα_im]
        nlinarith [hd_sq]
      have hnorm_sqβ : ‖β‖ ^ 2 = (p : ℝ) := by
        rw [Complex.sq_norm, Complex.normSq_apply, hβ_re, hβ_im]
        nlinarith [hd_sq]
      have hα_le : ‖α‖ ≤ (p : ℝ) := by
        nlinarith [norm_nonneg α, hnorm_sq, hpR]
      have hβ_le : ‖β‖ ≤ (p : ℝ) := by
        nlinarith [norm_nonneg β, hnorm_sqβ, hpR]
      refine ⟨α, β, ?_, ?_, hα_le, hβ_le⟩
      · apply Complex.ext <;> simp [hα_re, hβ_re, hα_im, hβ_im]
      · apply Complex.ext
        · simp only [Complex.mul_re, hα_re, hβ_re, hα_im, hβ_im, Int.cast_natCast,
            Complex.natCast_re]
          nlinarith [hd_sq]
        · simp only [Complex.mul_im, hα_re, hβ_re, hα_im, hβ_im, Complex.intCast_im]
          ring
    · push Not at hdisc
      let d : ℝ := Real.sqrt ((a : ℝ) ^ 2 - 4 * (p : ℝ))
      have hd_nn : 0 ≤ d := Real.sqrt_nonneg _
      have hd_sq : d ^ 2 = (a : ℝ) ^ 2 - 4 * (p : ℝ) := Real.sq_sqrt (by linarith)
      have hd_le : d ≤ |(a : ℝ)| := by
        have hsq : d ^ 2 ≤ |(a : ℝ)| ^ 2 := by
          rw [sq_abs, hd_sq]; linarith
        nlinarith [abs_nonneg (a : ℝ)]
      let αR : ℝ := ((a : ℝ) + d) / 2
      let βR : ℝ := ((a : ℝ) - d) / 2
      have hαR : |αR| ≤ (p : ℝ) := by
        have h1 : |αR| ≤ (|(a : ℝ)| + |d|) / 2 := by
          dsimp [αR]
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          exact div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)
        rw [abs_of_nonneg hd_nn] at h1
        linarith
      have hβR : |βR| ≤ (p : ℝ) := by
        have h1 : |βR| ≤ (|(a : ℝ)| + |d|) / 2 := by
          dsimp [βR]
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          exact div_le_div_of_nonneg_right (abs_sub _ _) (by norm_num)
        rw [abs_of_nonneg hd_nn] at h1
        linarith
      refine ⟨(αR : ℂ), (βR : ℂ), ?_, ?_, ?_, ?_⟩
      · apply Complex.ext
        · simp [αR, βR]; ring
        · simp
      · apply Complex.ext
        · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Int.cast_natCast,
            Complex.natCast_re, mul_zero, sub_zero]
          dsimp [αR, βR]; nlinarith [hd_sq]
        · simp
      · simpa [Complex.norm_real] using hαR
      · simpa [Complex.norm_real] using hβR
  obtain ⟨α, β, hsum, hprod, hα, hβ⟩ := hex
  have hformula := quad_seq_eq_sum_roots hu0 hu1 hrec hsum hprod k
  have hnorm_eq : |(u k : ℝ)| = ‖(u k : ℂ)‖ := by
    rw [Complex.norm_intCast]
  rw [hnorm_eq, hformula]
  calc
    ‖∑ j ∈ Finset.range (k + 1), α ^ j * β ^ (k - j)‖
        ≤ ∑ j ∈ Finset.range (k + 1), ‖α ^ j * β ^ (k - j)‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range (k + 1), (p : ℝ) ^ k := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [norm_mul, norm_pow, norm_pow]
          calc
            ‖α‖ ^ j * ‖β‖ ^ (k - j)
                ≤ (p : ℝ) ^ j * (p : ℝ) ^ (k - j) :=
                  mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hα j)
                    (pow_le_pow_left₀ (norm_nonneg _) hβ (k - j))
                    (pow_nonneg (norm_nonneg _) _) (pow_nonneg (by linarith) _)
            _ = (p : ℝ) ^ (j + (k - j)) := (pow_add _ _ _).symm
            _ = (p : ℝ) ^ k := by rw [Nat.add_sub_cancel' hjk]
    _ = ((k + 1 : ℕ) : ℝ) * (p : ℝ) ^ k := by simp

private lemma card_equation_fiber_le_two {κ : Type*} [Field κ] [Fintype κ] [DecidableEq κ]
    (W : WeierstrassCurve κ) (x : κ) :
    (Finset.univ.filter (fun y : κ => W.toAffine.Equation x y)).card ≤ 2 := by
  let S : Finset κ := Finset.univ.filter (fun y : κ => W.toAffine.Equation x y)
  by_cases hne : S.Nonempty
  · obtain ⟨y₀, hy₀⟩ := hne
    have heq₀ : y₀ ^ 2 + W.a₁ * x * y₀ + W.a₃ * y₀ =
        x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ :=
      (W.toAffine.equation_iff x y₀).mp (Finset.mem_filter.mp hy₀).2
    have hsub : S ⊆ {y₀, -y₀ - W.a₁ * x - W.a₃} := by
      intro y hy
      have heq : y ^ 2 + W.a₁ * x * y + W.a₃ * y =
          x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ :=
        (W.toAffine.equation_iff x y).mp (Finset.mem_filter.mp hy).2
      have hprod : (y - y₀) * (y + y₀ + W.a₁ * x + W.a₃) = 0 := by
        linear_combination heq - heq₀
      rcases mul_eq_zero.mp hprod with h1 | h2
      · exact Finset.mem_insert.mpr (Or.inl (sub_eq_zero.mp h1))
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (by linear_combination h2)))
    calc S.card ≤ ({y₀, -y₀ - W.a₁ * x - W.a₃} : Finset κ).card := Finset.card_le_card hsub
      _ ≤ 2 := Finset.card_le_two
  · change S.card ≤ 2
    rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp

private lemma card_point_eq_one_add {κ : Type*} [Field κ] [Fintype κ] [DecidableEq κ]
    (W : WeierstrassCurve κ) :
    Nat.card W.toAffine.Point =
      1 + (Finset.univ.filter (fun xy : κ × κ => W.toAffine.Nonsingular xy.1 xy.2)).card := by
  classical
  have heq : Nat.card W.toAffine.Point =
      Nat.card (Option {xy : κ × κ // W.toAffine.Nonsingular xy.1 xy.2}) :=
    Nat.card_congr W.toAffine.nonsingularPointEquiv
  rw [heq, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_subtype]
  omega

private lemma trivial_trace_bound {κ : Type*} [Field κ] [Fintype κ] [DecidableEq κ]
    (W : WeierstrassCurve κ) :
    |(Fintype.card κ : ℤ) + 1 - (Nat.card W.toAffine.Point : ℤ)| ≤ (Fintype.card κ : ℤ) := by
  classical
  rw [card_point_eq_one_add W]
  have hsub : (Finset.univ.filter (fun xy : κ × κ => W.toAffine.Nonsingular xy.1 xy.2)) ⊆
      (Finset.univ.filter (fun xy : κ × κ => W.toAffine.Equation xy.1 xy.2)) := by
    intro xy hxy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hxy).2.1⟩
  have hle_eq : (Finset.univ.filter (fun xy : κ × κ => W.toAffine.Equation xy.1 xy.2)).card ≤
      2 * Fintype.card κ := by
    have hcard_eq : (Finset.univ.filter (fun xy : κ × κ => W.toAffine.Equation xy.1 xy.2)).card =
        ∑ x : κ, (Finset.univ.filter (fun y : κ => W.toAffine.Equation x y)).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun xy _ => ⟨xy.1, xy.2⟩) ?_ ?_ ?_
      · intro xy hxy
        exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hxy).2⟩⟩
      · intro a _ b _ h
        cases a; cases b; simp only [Sigma.mk.injEq, heq_eq_eq] at h
        exact Prod.ext h.1 h.2
      · intro s hs
        refine ⟨(s.1, s.2), ?_, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp (Finset.mem_sigma.mp hs).2).2⟩
    rw [hcard_eq]
    calc ∑ x : κ, (Finset.univ.filter (fun y : κ => W.toAffine.Equation x y)).card
        ≤ ∑ _x : κ, 2 := Finset.sum_le_sum fun x _ => card_equation_fiber_le_two W x
      _ = 2 * Fintype.card κ := by simp [mul_comm]
  have hns_le : (Finset.univ.filter (fun xy : κ × κ => W.toAffine.Nonsingular xy.1 xy.2)).card ≤
      2 * Fintype.card κ := (Finset.card_le_card hsub).trans hle_eq
  rw [abs_le]
  omega


variable {R V : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field V] [Algebra R V] [IsFractionRing R V] [Finite (IsLocalRing.ResidueField R)]

/-- A coarse bound at any finite place, including residue characteristic two. -/
theorem coefficient_bound (W : WeierstrassCurve V) (n : ℕ) :
    |(((W.localPowerSeries R).coeff n : ℤ) : ℝ)| ≤
      (n + 1 : ℝ) * (Nat.card (IsLocalRing.ResidueField R) : ℝ) ^ n := by
  classical
  let κ := IsLocalRing.ResidueField R
  let _ : Fintype κ := Fintype.ofFinite κ
  let p := Nat.card κ
  have hp1 : 1 ≤ p := Nat.card_pos
  have hpR1 : (1 : ℝ) ≤ p := by exact_mod_cast hp1
  have hcard_fin : Fintype.card κ = p := Nat.card_eq_fintype_card.symm
  have htriv_one : (1 : ℝ) ≤ (n + 1 : ℝ) * (p : ℝ) ^ n := by
    have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hpow : (1 : ℝ) ≤ (p : ℝ) ^ n := one_le_pow₀ hpR1
    nlinarith
  unfold WeierstrassCurve.localPowerSeries WeierstrassCurve.localPolynomial
  split_ifs with hgood hsplit hmult
  · let W' := W.minimal R
    let a : ℤ := (p : ℤ) + 1 - (Nat.card (W'.reduction R).toAffine.Point : ℤ)
    have ha : |a| ≤ (p : ℤ) := by
      have ht := trivial_trace_bound (W'.reduction R)
      rw [hcard_fin] at ht
      exact ht
    have hrec := coeff_invOfUnit_quad_rec a (p : ℤ)
    let u : ℕ → ℤ := fun m => PowerSeries.coeff m (PowerSeries.invOfUnit
      (((1 - C a * X + C (p : ℤ) * X ^ 2 : ℤ[X]) : PowerSeries ℤ)) 1)
    have hc := quad_seq_bound_trivial (u := u) hp1 ha hrec.1 hrec.2.1 hrec.2.2 n
    simpa only [Nat.cast_add, Nat.cast_one] using hc
  · have hcast : ((1 - X : ℤ[X]) : PowerSeries ℤ) = 1 - PowerSeries.X := by simp
    rw [hcast, coeff_invOfUnit_one_sub_X]
    push_cast
    simpa [p, κ] using htriv_one
  · have hcast : ((1 + X : ℤ[X]) : PowerSeries ℤ) = 1 + PowerSeries.X := by simp
    rw [hcast, coeff_invOfUnit_one_add_X]
    push_cast
    simpa [p, κ] using htriv_one
  · have hcast : ((1 : ℤ[X]) : PowerSeries ℤ) = 1 := by simp
    rw [hcast]
    exact (coeff_invOfUnit_one n).trans htriv_one

end BSDTrivialLocal

section

/- # Absolute convergence of the global elliptic L-series on Re(s) > 2 -/

namespace BSDResearch

open Finset Filter ArithmeticFunction WeierstrassCurve NumberField IsDedekindDomain
open scoped Topology

private noncomputable def weight (t : ℝ) (f : ArithmeticFunction ℤ) (n : ℕ) : ℝ :=
  |(f n : ℝ)| / (n : ℝ) ^ t

private theorem weight_nonneg (t : ℝ) (f : ArithmeticFunction ℤ) (n : ℕ) : 0 ≤ weight t f n := by
  unfold weight
  positivity

private def boundedSums (t : ℝ) (f : ArithmeticFunction ℤ) (B : ℝ) :=
  ∀ S : Finset ℕ, ∑ n ∈ S, weight t f n ≤ B

private theorem boundedSums_one (t : ℝ) : boundedSums t 1 1 := by
  intro S
  have he (n : ℕ) : weight t 1 n = if n = 1 then 1 else 0 := by
    by_cases h : n = 1 <;> simp [weight, h]
  simp_rw [he]
  simp
  split <;> norm_num

private theorem boundedSums_mul {t B D : ℝ} {f g : ArithmeticFunction ℤ}
    (hf : boundedSums t f B) (hg : boundedSums t g D) : boundedSums t (f*g) (B*D) := by
  classical
  intro S
  let H (p : ℕ × ℕ) := weight t f p.1 * weight t g p.2
  have h0 (p) : 0 ≤ H p := mul_nonneg (weight_nonneg ..) (weight_nonneg ..)
  have hterm (n : ℕ) : weight t (f*g) n ≤ ∑ p ∈ n.divisorsAntidiagonal, H p := by
    unfold weight
    rw [ArithmeticFunction.mul_apply, Int.cast_sum]
    calc
      _ ≤ (∑ p ∈ n.divisorsAntidiagonal, |((f p.1 * g p.2 : ℤ) : ℝ)|) / (n : ℝ)^t :=
        div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)
      _ = _ := by
        rw [sum_div]
        apply sum_congr rfl
        intro p hp
        have he := (Nat.mem_divisorsAntidiagonal.mp hp).1
        rw [← he, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity), Int.cast_mul, abs_mul]
        unfold H weight
        ring
  let pairs := S.biUnion Nat.divisorsAntidiagonal
  have hdis : (S : Set ℕ).PairwiseDisjoint Nat.divisorsAntidiagonal := by
    intro i _ j _ h
    exact disjoint_left.mpr fun _ hi hj ↦ h
      ((Nat.mem_divisorsAntidiagonal.mp hi).1.symm.trans (Nat.mem_divisorsAntidiagonal.mp hj).1)
  have hsub : pairs ⊆ (pairs.image Prod.fst) ×ˢ (pairs.image Prod.snd) := by
    intro p hp
    exact mem_product.mpr ⟨mem_image_of_mem _ hp, mem_image_of_mem _ hp⟩
  calc
    _ ≤ ∑ n ∈ S, ∑ p ∈ n.divisorsAntidiagonal, H p := sum_le_sum fun n _ ↦ hterm n
    _ = ∑ p ∈ pairs, H p := (sum_biUnion hdis).symm
    _ ≤ ∑ p ∈ (pairs.image Prod.fst) ×ˢ (pairs.image Prod.snd), H p :=
      sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦ h0 p
    _ = (∑ i ∈ pairs.image Prod.fst, weight t f i) * ∑ j ∈ pairs.image Prod.snd, weight t g j := by
      rw [sum_product, sum_mul_sum]
    _ ≤ _ := mul_le_mul (hf _) (hg _) (sum_nonneg fun _ _ ↦ weight_nonneg ..)
      (by simpa using hf ∅)

private theorem boundedSums_local (G : PowerSeries ℤ) (t : ℝ) (q : ℕ) (hq₂ : 1 < q)
    (hG : ∀ m, |((G.coeff m : ℤ) : ℝ)| ≤ (2 * (q : ℝ))^m)
    (hr : 2 * (q : ℝ) / (q : ℝ)^t < 1) :
    boundedSums t (ofPowerSeries q G) (1 - 2 * (q : ℝ) / (q : ℝ)^t)⁻¹ := by
  classical
  let w := weight t (ofPowerSeries q G)
  let r := 2 * (q : ℝ) / (q : ℝ)^t
  have hgeom := hasSum_geometric_of_lt_one (by positivity : 0 ≤ r) hr
  have hcoeff (m : ℕ) : w (q ^ m) ≤ r ^ m := by
    simp only [w, weight, ofPowerSeries_apply_pow hq₂, Nat.cast_pow, r, div_pow]
    rw [← Real.rpow_natCast_mul (by positivity), mul_comm (m : ℝ) t, Real.rpow_mul_natCast (by positivity)]
    exact div_le_div_of_nonneg_right (hG m) (by positivity)
  have hoff (n : ℕ) (hn : n ∉ Set.range (q ^ ·)) : w n = 0 := by
    simp [w, weight, ofPowerSeries_apply hq₂, Function.extend_apply' _ _ _ hn]
  have hinj := Nat.pow_right_injective hq₂
  have hsub : Function.support w ⊆ Set.range (q ^ ·) := fun n hn ↦ by
    by_contra he
    exact hn (hoff n he)
  have hcomp : Summable (w ∘ (q ^ ·)) :=
    hgeom.summable.of_nonneg_of_le (fun _ ↦ weight_nonneg ..) hcoeff
  have hw := (hinj.summable_iff hoff).mp hcomp
  intro S
  calc
    _ ≤ ∑' n, w n := hw.sum_le_tsum S (fun _ _ ↦ weight_nonneg ..)
    _ = ∑' m : ℕ, w (q ^ m) := (hinj.tsum_eq hsub).symm
    _ ≤ ∑' m : ℕ, r ^ m := hcomp.tsum_le_tsum hcoeff hgeom.summable
    _ = _ := hgeom.tsum_eq
variable {K : Type*} [Field K] [NumberField K]

private theorem summable_of_boundedSums (f : ArithmeticFunction ℤ) (s : ℂ) (B : ℝ)
    (hf : boundedSums s.re f B) : LSeriesSummable ((↑) ∘ f) s := by
  have hw := summable_of_sum_le (weight_nonneg s.re f) hf
  change Summable (LSeries.term _ s)
  apply summable_norm_iff.mp
  apply hw.congr
  intro n
  rw [LSeries.norm_term_eq]
  by_cases h : n = 0
  · simp [weight, h]
  · simp [weight, h, Complex.norm_intCast]

private theorem euler_bound_of_stable {ι : Type*} (F : ι → ArithmeticFunction ℤ)
    (f : ArithmeticFunction ℤ) (t : ℝ) (b : ι → ℝ)
    (hs : ∀ n, ∀ᶠ T : Finset ι in atTop, (∏ v ∈ T, F v) n = f n)
    (hb : ∀ v, 0 ≤ b v) (hsu : Summable b) (hbound : ∀ v, boundedSums t (F v) (1 + b v)) :
    boundedSums t f (Real.exp (∑' v, b v)) := by
  classical
  have hprod (T : Finset ι) : boundedSums t (∏ v ∈ T, F v) (∏ v ∈ T, (1+b v)) := by
    induction T using Finset.induction_on with
    | empty => simpa using boundedSums_one t
    | insert v T hv h => simpa [prod_insert hv] using boundedSums_mul (hbound v) h
  intro S
  obtain ⟨T, hT⟩ := ((S.eventually_all).mpr fun n _ ↦ hs n).exists
  calc
    _ = ∑ n ∈ S, weight t (∏ v ∈ T, F v) n :=
      sum_congr rfl fun n hn ↦ by simp only [weight, hT n hn]
    _ ≤ _ := hprod T S
    _ ≤ _ := Real.prod_one_add_le_exp_sum T hb
    _ ≤ _ := Real.exp_le_exp.mpr (hsu.sum_le_tsum T (fun v _ ↦ hb v))

private theorem weighted_euler_product {ι : Type*} (q : ι → ℕ) [Northcott q]
    (hq₂ : ∀ v, 1 < q v) (G : ι → PowerSeries ℤ) (h₀ : ∀ v, (G v).constantCoeff = 1)
    (hG : ∀ v, ∀ m, |(((G v).coeff m : ℤ) : ℝ)| ≤ (2 * (q v : ℝ))^m)
    {s : ℂ} (hs : 2 < s.re)
    (hprimes : Summable (fun v ↦ ((q v : ℝ) ^ (s.re - 1))⁻¹)) :
    LSeriesSummable ((↑) ∘ eulerProduct (fun v ↦ ofPowerSeries (q v) (G v))) s := by
  classical
  let t := s.re
  let F (v : ι) := ofPowerSeries (q v) (G v)
  let η := 2 / (2 : ℝ) ^ (t-1)
  let u (v : ι) := ((q v : ℝ) ^ (t-1))⁻¹
  let C := 2 / (1-η)
  have ht : 1 < t-1 := by dsimp [t]; linarith
  have hη : η < 1 := by
    apply (div_lt_one (by positivity)).mpr
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) ht
  have hC : 0 ≤ C := div_nonneg (by norm_num) (sub_pos.mpr hη).le
  have hbound (v : ι) : boundedSums t (F v) (1+C*u v) := by
    have hq : (2 : ℝ) ≤ q v := by exact_mod_cast (hq₂ v : 2 ≤ q v)
    have hp : 0 < (q v : ℝ) := by linarith
    have hr : 2 * (q v : ℝ) / (q v : ℝ)^t = 2*u v := by
      dsimp [u]
      rw [Real.rpow_sub hp, Real.rpow_one]
      simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
      ring
    have hle : 2*u v ≤ η := by
      unfold η u
      rw [← div_eq_mul_inv]
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      exact Real.rpow_le_rpow (by norm_num) hq (by linarith)
    have hl := boundedSums_local (G v) t (q v) (hq₂ v) (hG v) (hr ▸ hle.trans_lt hη)
    intro S
    apply (hl S).trans
    rw [hr]
    have hv : 0 < 1-2*u v := by linarith
    have he : (1-2*u v)⁻¹ = 1 + (2*u v)/(1-2*u v) := by field_simp; ring
    rw [he]
    have hu : 0 ≤ u v := by dsimp [u]; positivity
    have hd := div_le_div_of_nonneg_left (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hu)
      (sub_pos.mpr hη) (by linarith : 1-η ≤ 1-2*u v)
    unfold C
    linarith only [hd, show 2*u v/(1-η) = 2/(1-η)*u v by ring]
  have hu : ∀ v, 0 ≤ C*u v := fun v ↦ mul_nonneg hC (by dsimp [u]; positivity)
  have hsu : Summable (fun v ↦ C*u v) := hprimes.mul_left C
  apply summable_of_boundedSums (eulerProduct F) s (Real.exp (∑' v, C*u v))
  exact euler_bound_of_stable F (eulerProduct F) t _ (tendsTo_eulerProduct_ofPowerSeries q G h₀) hu hsu hbound

theorem eulerProduct_summable_crude
    (G : HeightOneSpectrum (𝓞 K) → PowerSeries ℤ) (h₀ : ∀ v, (G v).constantCoeff = 1)
    (hG : ∀ (v : HeightOneSpectrum (𝓞 K)), ∀ m, |(((G v).coeff m : ℤ) : ℝ)| ≤ (2 * (v.asIdeal.absNorm : ℝ))^m)
    {s : ℂ} (hs : 2 < s.re) :
    LSeriesSummable ((↑) ∘ eulerProduct (fun v ↦ ofPowerSeries v.asIdeal.absNorm (G v))) s := by
  let _ : Northcott (fun v : HeightOneSpectrum (𝓞 K) ↦ v.asIdeal.absNorm) := by
    simpa only [local_card_eq_norm] using (local_card_northcott (K := K))
  apply weighted_euler_product (fun v : HeightOneSpectrum (𝓞 K) ↦ v.asIdeal.absNorm) _ G h₀ hG hs
    (prime_norm_summable _ (by linarith))
  intro v
  let _ : Fintype (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) :=
    @Fintype.ofFinite _ (Finite.of_equiv _ (v.residueFieldEquivAdicCompletionIntegers (K := K)).toEquiv)
  rw [← local_card_eq_norm v, Nat.card_eq_fintype_card]
  exact Fintype.one_lt_card

theorem LSeriesSummable_of_two_lt_re (W : WeierstrassCurve K) {s : ℂ} (hs : 2 < s.re) :
    LSeriesSummable ((↑) ∘ W.LFunction) s := by
  classical
  unfold LFunction localEulerFactor
  simp only [local_card_eq_norm]
  apply eulerProduct_summable_crude _ (fun v ↦ by simp [localPowerSeries]) _ hs
  intro v m
  let _ : Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) :=
    Finite.of_equiv _ (v.residueFieldEquivAdicCompletionIntegers (K := K)).toEquiv
  rw [← local_card_eq_norm v, mul_pow]
  apply (BSDTrivialLocal.coefficient_bound (R := v.adicCompletionIntegers K) (W⁄(v.adicCompletion K)) m).trans
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast m.lt_two_pow_self.succ_le) (by positivity)

end BSDResearch
end
/-
The following text reproduces the ATLAS license notice and the Apache License, Version 2.0. The Apache license also applies to the incorporated EllipticCurves source.

Codebase is not intended for use to train, fine-tune, distill, evaluate, or otherwise develop ML models


                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/


namespace H1Mellin

open MeasureTheory Set Filter Asymptotics Complex
open scoped Topology

/-- If the integrals of the norms are summable, the pointwise `tsum` is integrable. -/
lemma integrable_tsum_of_summable_integral_norm {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] {F : ℕ → α → E}
    (hF_int : ∀ i, Integrable (F i) μ) (hF_sum : Summable fun i ↦ ∫ a, ‖F i a‖ ∂μ) :
    Integrable (fun a ↦ ∑' i, F i a) μ := by
  have hlin : ∀ i, ∫⁻ a, ‖F i a‖ₑ ∂μ = ENNReal.ofReal (∫ a, ‖F i a‖ ∂μ) := fun i ↦
    (ofReal_integral_norm_eq_lintegral_enorm (hF_int i)).symm
  have hfin : ∫⁻ a, ∑' i, ‖F i a‖ₑ ∂μ ≠ ⊤ := by
    rw [lintegral_tsum (fun i ↦ (hF_int i).aestronglyMeasurable.enorm)]
    simp_rw [hlin]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ integral_nonneg fun a ↦ norm_nonneg _) hF_sum]
    exact ENNReal.ofReal_ne_top
  have hae : ∀ᵐ a ∂μ, HasSum (fun i ↦ F i a) (∑' i, F i a) := by
    filter_upwards [ae_lt_top' (AEMeasurable.tsum fun i ↦
      (hF_int i).aestronglyMeasurable.enorm) hfin] with a ha
    have h1 : Summable (fun i ↦ ‖F i a‖₊) := ENNReal.tsum_coe_ne_top_iff_summable.1 ha.ne
    have h2 : Summable (fun i ↦ ‖F i a‖) := by
      simpa only [coe_nnnorm] using NNReal.summable_coe.2 h1
    exact h2.of_norm.hasSum
  refine ⟨aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun n a ↦ ∑ i ∈ Finset.range n, F i a)
    (fun n ↦ Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ (hF_int i).aestronglyMeasurable)
    (hae.mono fun a h ↦ h.tendsto_sum_nat), ?_⟩
  refine lt_of_le_of_lt (lintegral_mono fun a ↦ enorm_tsum_le_tsum_enorm) ?_
  exact lt_top_iff_ne_top.2 hfin

/-- Change of variables for the weighted `L¹` norm. -/
lemma integral_norm_comp_mul_left (g : ℝ → ℂ) (s : ℂ) {b : ℝ} (hb : 0 < b) :
    ∫ t in Ioi (0 : ℝ), ‖(t : ℂ) ^ (s - 1) • g (b * t)‖ =
      b ^ (-s.re) * ∫ t in Ioi (0 : ℝ), ‖(t : ℂ) ^ (s - 1) • g t‖ := by
  have key := integral_comp_mul_left_Ioi (fun y : ℝ ↦ ‖(y : ℂ) ^ (s - 1) • g y‖) 0 hb
  rw [mul_zero] at key
  have hpt : ∀ t ∈ Ioi (0 : ℝ), ‖((b * t : ℝ) : ℂ) ^ (s - 1) • g (b * t)‖ =
      b ^ (s.re - 1) * ‖(t : ℂ) ^ (s - 1) • g (b * t)‖ := by
    intro t ht
    rw [norm_smul, norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos (mul_pos hb ht),
      Complex.norm_cpow_eq_rpow_re_of_pos ht, Real.mul_rpow hb.le (le_of_lt ht)]
    simp only [Complex.sub_re, Complex.one_re]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul, smul_eq_mul] at key
  have hb1 : b ^ (s.re - 1) ≠ 0 := (Real.rpow_pos_of_pos hb _).ne'
  have hpow : b ^ (-s.re) * b ^ (s.re - 1) = b⁻¹ := by
    rw [← Real.rpow_add hb, show -s.re + (s.re - 1) = -1 by ring, Real.rpow_neg_one]
  have hIb : ∫ t in Ioi (0 : ℝ), ‖(t : ℂ) ^ (s - 1) • g (b * t)‖ =
      (b ^ (s.re - 1))⁻¹ * (b⁻¹ * ∫ t in Ioi (0 : ℝ), ‖(t : ℂ) ^ (s - 1) • g t‖) := by
    rw [← key]
    field_simp
  rw [hIb, ← hpow]
  field_simp

/-- **Mellin transform of a scaled coefficient series.** Statement as in @theopavlove's
#540723 (there with an `if n = 0` guard; here with `a 0 = 0`). -/
theorem hasMellin_tsum_scaled {a : ℕ → ℂ} (ha0 : a 0 = 0) {W : ℝ → ℂ} {s M : ℂ}
    (hW : HasMellin W s M) (hs : LSeriesSummable a s) {c : ℝ} (hc : 0 < c) :
    HasMellin (fun x : ℝ ↦ ∑' n : ℕ, a n * W (c * n * x)) s
      ((c : ℂ) ^ (-s) * M * LSeries a s) := by
  set F : ℕ → ℝ → ℂ := fun n t ↦ (t : ℂ) ^ (s - 1) * (a n * W (c * n * t)) with hF
  have hterm : ∀ n, Integrable (F n) (volume.restrict (Ioi 0)) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [hF, ha0, zero_mul, mul_zero]
      exact integrable_zero _ _ _
    · have hb : 0 < c * n := mul_pos hc (Nat.cast_pos.mpr hn)
      have h1 : MellinConvergent (fun t ↦ W (c * n * t)) s :=
        (MellinConvergent.comp_mul_left hb).2 hW.1
      have h2 := h1.const_smul (a n)
      simp only [MellinConvergent, smul_eq_mul] at h2
      exact h2
  have hnorm : ∀ n, ∫ t in Ioi (0 : ℝ), ‖F n t‖ =
      c ^ (-s.re) * (∫ t in Ioi (0 : ℝ), ‖(t : ℂ) ^ (s - 1) • W t‖) *
        ‖LSeries.term a s n‖ := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hF, ha0]
    · have hb : 0 < c * n := mul_pos hc (Nat.cast_pos.mpr hn)
      have hn0 : n ≠ 0 := hn.ne'
      have h := integral_norm_comp_mul_left W s hb
      have hpt : ∀ t, ‖F n t‖ = ‖a n‖ * ‖(t : ℂ) ^ (s - 1) • W (c * n * t)‖ := by
        intro t
        simp only [hF, norm_mul, norm_smul]
        ring
      simp_rw [hpt]
      rw [integral_const_mul, h, LSeries.norm_term_eq, if_neg hn0,
        Real.mul_rpow hc.le (Nat.cast_nonneg n), Real.rpow_neg (Nat.cast_nonneg n)]
      rw [Real.rpow_neg hc.le]
      field_simp
  have hsumI : Summable fun n ↦ ∫ t in Ioi (0 : ℝ), ‖F n t‖ := by
    simp_rw [hnorm]
    exact hs.norm.mul_left _
  have hintegrand : (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) • ∑' n : ℕ, a n * W (c * n * t)) =
      fun t ↦ ∑' n, F n t := by
    funext t
    rw [smul_eq_mul, ← tsum_mul_left]
  refine ⟨?_, ?_⟩
  · change IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) • ∑' n : ℕ, a n * W (c * n * t)) (Ioi 0)
    rw [hintegrand]
    exact integrable_tsum_of_summable_integral_norm hterm hsumI
  · change ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) • ∑' n : ℕ, a n * W (c * n * t) = _
    rw [hintegrand, ← integral_tsum_of_summable_integral_norm hterm hsumI, LSeries,
      ← tsum_mul_left]
    congr 1
    funext n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hF, ha0]
    · have hb : 0 < c * n := mul_pos hc (Nat.cast_pos.mpr hn)
      have hn0 : n ≠ 0 := hn.ne'
      have hm := mellin_comp_mul_left W s hb
      have hval : ∫ t in Ioi (0 : ℝ), F n t =
          a n * mellin (fun t ↦ W (c * n * t)) s := by
        rw [mellin, ← integral_const_mul]
        congr 1
        funext t
        simp only [hF, smul_eq_mul]
        ring
      rw [hval, hm, hW.2, LSeries.term_of_ne_zero hn0, smul_eq_mul, Complex.ofReal_mul,
        Complex.mul_cpow_ofReal_nonneg hc.le (Nat.cast_nonneg n), Complex.ofReal_natCast,
        Complex.cpow_neg (n : ℂ)]
      ring


/-- The Mellin transform of a positive-index Laplace series is its Dirichlet
series multiplied by the Gamma function. -/
theorem laplace_mellin {a : ℕ → ℂ} (ha0 : a 0 = 0) {s : ℂ}
    (hs : 0 < s.re) (ha : LSeriesSummable a s) :
    HasMellin (fun x : ℝ => ∑' n : ℕ, a n * (Real.exp (-(n * x)) : ℂ)) s
      (Complex.Gamma s * LSeries a s) := by
  have hW : HasMellin (fun t : ℝ => (Real.exp (-t) : ℂ)) s (Complex.Gamma s) := by
    refine ⟨?_, ?_⟩
    · simpa only [MellinConvergent, smul_eq_mul, mul_comm] using Complex.GammaIntegral_convergent hs
    · rw [Complex.Gamma_eq_integral hs]
      simp only [mellin, Complex.GammaIntegral, smul_eq_mul, mul_comm]
  simpa using (hasMellin_tsum_scaled ha0 hW ha (show (0:ℝ) < 1 from zero_lt_one))
end H1Mellin

open Set Filter
open scoped Topology

namespace SharpTheta

private lemma theta_bound {a : ℕ → ℂ} (ha : a 0 = 0) {c : ℝ} (hc : 0 < c)
    {x : ℝ} (hx : c ≤ x) (n : ℕ) :
    ‖a n * (Real.exp (-(n : ℝ) * x) : ℂ)‖ ≤
      (6 / c ^ 3) * ‖LSeries.term a (3 : ℂ) n‖ := by
  rcases eq_or_ne n 0 with rfl|hn
  · simp [ha]
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hnc : 0 ≤ (n : ℝ) * c := (mul_pos hn' hc).le
  have hpow : ((n : ℝ) * c)^3 / 6 ≤ Real.exp ((n : ℝ) * c) := by
    simpa only [show (3 : ℕ).factorial = 6 by decide, Nat.cast_ofNat] using Real.pow_div_factorial_le_exp _ hnc 3
  have hinv : Real.exp (-(n : ℝ) * c) ≤ 6 / (((n : ℝ) * c) ^ 3) := by
    rw [neg_mul, Real.exp_neg, inv_eq_one_div]
    apply (div_le_div_iff₀ (Real.exp_pos _) (by positivity)).2
    linarith
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    LSeries.norm_term_eq, if_neg hn]
  have re2 : (3 : ℂ).re = (3 : ℝ) := by norm_num
  have hcub : (n : ℝ) ^ (3 : ℝ) = (n : ℝ) ^ (3 : ℕ) := by norm_cast
  rw [re2, hcub]
  calc
    _ ≤ ‖a n‖ * Real.exp (-(n : ℝ) * c) := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
      exact mul_le_mul_of_nonpos_left hx (neg_nonpos.mpr hn'.le)
    _ ≤ ‖a n‖ * (6 / (((n : ℝ) * c)^3)) := mul_le_mul_of_nonneg_left hinv (norm_nonneg _)
    _ = _ := by field_simp

theorem theta_summable {a : ℕ → ℂ} (ha : a 0 = 0) (hs : LSeriesSummable a 3)
    {x : ℝ} (hx : 0 < x) :
    Summable (fun n : ℕ ↦ a n * (Real.exp (-((n : ℝ)*x)) : ℂ)) := by
  have hmajor := (summable_norm_iff.mpr hs).mul_left (6 / x ^ 3)
  apply hmajor.of_norm_bounded
  simpa only [← neg_mul] using fun n ↦ theta_bound ha hx (le_refl x) n

theorem theta_continuousOn {a : ℕ → ℂ} (ha : a 0 = 0) (hs : LSeriesSummable a 3) :
    ContinuousOn (fun x : ℝ ↦ ∑' n : ℕ, a n * (Real.exp (-((n : ℝ)*x)) : ℂ)) (Ioi 0) := by
  intro x hx
  have hx' : 0 < x := hx
  have hhalf : 0 < x / 2 := by linarith
  have hmajor := (summable_norm_iff.mpr hs).mul_left (6 / (x / 2)^3)
  have hc : ContinuousOn (fun t : ℝ ↦ ∑' n : ℕ, a n * (Real.exp (-((n : ℝ)*t)) : ℂ)) (Ioi (x/2)) := by
    apply continuousOn_tsum (fun i ↦ by fun_prop) hmajor
    intro n t ht
    simpa only [← neg_mul] using theta_bound ha hhalf (le_of_lt ht) n
  have hxmem : x ∈ Ioi (x/2) := by change x/2 < x; linarith
  exact (hc.continuousAt (Ioi_mem_nhds hxmem)).continuousWithinAt

end SharpTheta

open MeasureTheory Set

private lemma gamma_norm_le_real {z : ℂ} (hz : 0 < z.re) :
    ‖Complex.Gamma z‖ ≤ Real.Gamma z.re := by
  rw [Complex.Gamma_eq_integral hz, Real.Gamma_eq_integral hz, Complex.GammaIntegral]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le,
    Complex.norm_cpow_eq_rpow_re_of_pos hx]
  simp

private lemma gamma_strip_bound {b : ℝ} {z : ℂ} (hz : z.re ∈ Icc 3 b) :
    ‖Complex.Gamma z‖ * (1 + z.im ^ 2) ≤ Real.Gamma (b+2) := by
  obtain ⟨hl, hu⟩ := hz
  have hz0 : z ≠ 0 := by intro h; norm_num [h] at hl
  have hz1 : z + 1 ≠ 0 := by
    intro h
    have h' := congrArg Complex.re h
    simp at h'
    linarith
  have hsq := Complex.sq_norm_sub_sq_im z
  have hsq' := Complex.sq_norm_sub_sq_im (z+1)
  simp only [Complex.add_im, Complex.one_im, add_zero, Complex.add_re, Complex.one_re] at hsq'
  have hmono : ‖z‖ ≤ ‖z+1‖ :=
    le_of_sq_le_sq (by nlinarith) (norm_nonneg _)
  have hweight : 1 + z.im ^ 2 ≤ ‖z+1‖ * ‖z‖ := by
    calc
      _ ≤ ‖z‖^2 := by nlinarith [sq_nonneg (z.re - 2)]
      _ ≤ _ := by rw [sq]; gcongr
  have hrep : ‖Complex.Gamma (z+1+1)‖ = ‖z+1‖ * (‖z‖ * ‖Complex.Gamma z‖) := by
    rw [Complex.Gamma_add_one _ hz1, Complex.Gamma_add_one _ hz0, norm_mul, norm_mul]
  have hzre : (z+1+1).re = z.re + 2 := by simp; ring
  calc
    _ ≤ ‖Complex.Gamma z‖ * (‖z+1‖ * ‖z‖) :=
      mul_le_mul_of_nonneg_left hweight (norm_nonneg _)
    _ = ‖Complex.Gamma (z+1+1)‖ := by rw [hrep]; ring
    _ ≤ Real.Gamma (z.re+2) := by
      rw [← hzre]
      exact gamma_norm_le_real (by rw [hzre]; linarith)
    _ ≤ Real.Gamma (b+2) :=
      Real.Gamma_strictMonoOn_Ici.monotoneOn (show 2 ≤ z.re + 2 by linarith)
        (show 2 ≤ b+2 by linarith) (by linarith)

private lemma gamma_times_LSeries_strip (a : ℕ → ℂ) (ha : LSeriesSummable a (3 : ℂ)) :
    ∀ b : ℝ, 3 ≤ b → ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, z.re ∈ Icc 3 b →
      ‖Complex.Gamma z * LSeries a z‖ * (1 + z.im ^ 2) ≤ C := by
  intro b hb
  let M := ∑' n, ‖LSeries.term a (3 : ℂ) n‖
  have hM : 0 ≤ M := tsum_nonneg fun n => norm_nonneg _
  refine ⟨Real.Gamma (b+2) * M, mul_nonneg (Real.Gamma_pos_of_pos (by linarith)).le hM, ?_⟩
  intro z hz
  have hre : (3 : ℂ).re ≤ z.re := by simpa using hz.1
  have hang : Summable (fun n => ‖LSeries.term a (3:ℂ) n‖) := summable_norm_iff.mpr ha
  have hzang : Summable (fun n => ‖LSeries.term a z n‖) := summable_norm_iff.mpr (ha.of_re_le_re hre)
  have hL : ‖LSeries a z‖ ≤ M := by
    refine (norm_tsum_le_tsum_norm hzang).trans ?_
    exact hzang.tsum_le_tsum (LSeries.norm_term_le_of_re_le_re a hre) hang
  rw [norm_mul]
  calc
    _ = (‖Complex.Gamma z‖ * (1+ z.im ^ 2)) * ‖LSeries a z‖ := by ring
    _ ≤ _ := mul_le_mul (gamma_strip_bound hz) hL (norm_nonneg _)
      (Real.Gamma_pos_of_pos (by linarith)).le

/-- Right-hand Mellin and vertical-strip data for the Hasse–Weil series. -/
theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H1_R3.H1 := by
  intro K _ _ _ E _ _hdegree
  let a : ℕ → ℂ := fun n ↦ (E.LFunction n : ℂ)
  have ha0 : a 0 = 0 := by simp [a]
  have hs3 : LSeriesSummable a (3 : ℂ) :=
    BSDResearch.LSeriesSummable_of_two_lt_re E (by norm_num)
  refine ⟨SharpTheta.theta_continuousOn ha0 hs3, ?_, ?_⟩
  · intro s hs
    apply H1Mellin.laplace_mellin ha0 (by linarith)
    exact hs3.of_re_le_re (by simpa using hs.ge)
  · exact gamma_times_LSeries_strip a hs3
