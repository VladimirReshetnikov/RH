import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.GeneratedRealCharacterTable
import IPRADerivations.AnalyticNumberTheory.DirichletCharacters.Real.RealCharEvaluatorOne
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalLowerBounds

/-! Consume the existing signed reciprocal bounds on the actual generated
character's compiled real table. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.GeneratedRealCharacterMargin

open_ipra
open LeanProofs.IPRA.Analysis
open GeneratedExponentTables (count)
open GeneratedRealCharacterDigits (squarePrincipal)
open GeneratedRealCharacterTable (positiveBody negativeBody signed_multiplicative signed_identity
  signed_negative_unit signed_disjoint signed_unit_partition signed_carries_units modulus_two_le)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The signed rows of a nonprincipal real character have equal mass. -/
theorem signed_mean (q o : PTm n) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q))
    (ho : Γ ⊢[PRAAx] lt o (count q)) (hSquare : Γ ⊢[PRAAx] squarePrincipal q o) :
    Γ ⊢[PRAAx] ap2 (sumF positiveBody) q (pairT q o) ≐ ap2 (sumF negativeBody) q (pairT q o) := by
  have mul := signed_multiplicative q o hq ho hSquare
  have u := signed_negative_unit q o ho
  have hq1 := Common.one_le_of_pos hq
  exact real_char_period_cancel positiveBody negativeBody (modulus_two_le q o hq ho)
    u.andE₂.andE₁ u.andE₁ (real_periodic_mul positiveBody negativeBody hq1 mul.andE₁ mul.andE₂)
    u.andE₂.andE₂.andE₁ u.andE₂.andE₂.andE₂

/-- Each sign occurs `φ(q)/2` times, so the scale `L` can be as small as
`1 + φ(q)/2` in both the cutoff and the margin. -/
theorem reciprocal_margin_of_count (q o L Y : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hSquare : Γ ⊢[PRAAx] squarePrincipal q o)
    (hL : Γ ⊢[PRAAx] le (succ (half (Totient.phi q))) L) (hY : Γ ⊢[PRAAx] le (num 4 * (L * L)) Y) :
    let T := (reciprocalCharacter positiveBody negativeBody).sum Y (pairT Y (pairT q (pairT q o)))
    Γ ⊢[PRAAx] le (num 3 * Products.fact Y + num 8 * L * T.neg) (num 8 * L * T.pos) := by
  have mul := signed_multiplicative q o hq ho hSquare
  have identity := signed_identity q o ho
  have hq1 := Common.one_le_of_pos hq
  have mean := signed_mean q o hq ho hSquare
  have mass := real_char_count_eq_half_totient positiveBody negativeBody (signed_unit_partition q o ho) mean
  exact real_char_finite_reciprocal_margin_of_count positiveBody negativeBody hq1 mul.andE₁ mul.andE₂
    (signed_disjoint q o) identity.andE₁ identity.andE₂ mean
    (le_congr (congrSucc mass).eqSymm (.eqRefl _) hL) hY

/-- Apply the finite reciprocal margin at every admissible cutoff to
the signed tables of the actual generated ordinal. -/
theorem reciprocal_margin (q o Y : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hSquare : Γ ⊢[PRAAx] squarePrincipal q o) (hY : Γ ⊢[PRAAx] le (num 4*(q*q)) Y) :
    let T := (reciprocalCharacter positiveBody negativeBody).sum Y (pairT Y (pairT q (pairT q o)))
    Γ ⊢[PRAAx] le (num 3*Products.fact Y+num 8*q*T.neg) (num 8*q*T.pos) :=
  reciprocal_margin_of_count q o q Y hq ho hSquare (half_totient_succ_le (modulus_two_le q o hq ho)) hY

/-- The bound `23/(64L)` holds when rounding costs at most `1/(64L)`. -/
theorem rounded_margin_of_count (q o L Y K : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hSquare : Γ ⊢[PRAAx] squarePrincipal q o)
    (hL : Γ ⊢[PRAAx] le (succ (half (Totient.phi q))) L) (hY : Γ ⊢[PRAAx] le (num 4 * (L * L)) Y)
    (hR : Γ ⊢[PRAAx] le (num 64 * L * Y) (pw two K)) :
    let U := realOneTable positiveBody negativeBody Y q K (pairT q o)
    Γ ⊢[PRAAx] le (num 23 * pw two K + num 64 * L * U.neg) (num 64 * L * U.pos) := by
  intro U
  have carry := signed_carries_units q o ho
  exact reciprocal_margin_after_rounding U
    (real_one_table_margin_with_rounding positiveBody negativeBody Y K (num 3) (num 8 * L)
      (Common.one_le_of_pos hq) (signed_disjoint q o) carry.andE₁ carry.andE₂
      (reciprocal_margin_of_count q o L Y hq ho hSquare hL hY)) hR

/-- Use the period count directly, with no cutoff or precision assumptions. -/
theorem rounded_margin_at_count (q o : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hSquare : Γ ⊢[PRAAx] squarePrincipal q o) :
    let L := succ (half (Totient.phi q))
    let K := realOneCountPrecision L
    let U := realOneTable positiveBody negativeBody (realOneCountCutoff L) q K (pairT q o)
    Γ ⊢[PRAAx] le (num 23 * pw two K + num 64 * L * U.neg) (num 64 * L * U.pos) := by
  intro L K U
  exact rounded_margin_of_count q o L (realOneCountCutoff L) K hq ho hSquare
    (le_refl L) (le_refl _) (real_one_count_precision L).andE₁

/-- Every longer prefix at equal or greater precision has signed margin
at least `1/(4L)`. No alignment with the period is needed. -/
theorem later_margin_at_count (q o M K : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hSquare : Γ ⊢[PRAAx] squarePrincipal q o)
    (hM : Γ ⊢[PRAAx] le (realOneCountCutoff (succ (half (Totient.phi q)))) M)
    (hK : Γ ⊢[PRAAx] le (realOneCountPrecision (succ (half (Totient.phi q)))) K) :
    let L := succ (half (Totient.phi q))
    let V := realOneTable positiveBody negativeBody M q K (pairT q o)
    Γ ⊢[PRAAx] le (pw two K + num 4 * L * V.neg) (num 4 * L * V.pos) := by
  intro L V
  have carry := signed_carries_units q o ho
  have mean := signed_mean q o hq ho hSquare
  have mass := real_char_count_eq_half_totient positiveBody negativeBody (signed_unit_partition q o ho) mean
  exact real_one_quarter_margin V (real_one_uniform_margin positiveBody negativeBody
    (Common.one_le_of_pos hq) (signed_disjoint q o) carry.andE₁ carry.andE₂ mean
    (le_congr mass.eqSymm (.eqRefl _) (le_succ_self _)) (le_refl one) hM (real_one_later_budget hK)
    (fun Y => reciprocal_margin_of_count q o L Y hq ho hSquare (le_refl L)))

/-- The fixed dyadic signed evaluator also has the checked lower margin. -/
theorem rounded_margin (q o : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hSquare : Γ ⊢[PRAAx] squarePrincipal q o) :
    let K := realOnePrecision q
    let U := realOneTable positiveBody negativeBody (realOneCutoff q) q K (pairT q o)
    Γ ⊢[PRAAx] le (num 23*pw two K+num 64*q*U.neg) (num 64*q*U.pos) :=
  rounded_margin_of_count q o q (realOneCutoff q) (realOnePrecision q) hq ho hSquare
    (half_totient_succ_le (modulus_two_le q o hq ho)) (real_one_cutoff_ge q)
    (real_one_precision q (Common.one_le_of_pos hq))

open GaussianRationalHorner (ofGaussian ofGaussian_represents positive_product)
open ComplexLogarithmRemainder (code normSq normSq_code)
open GaussianRationalLowerBounds (lower lower_from_representation)

local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

/-- The actual factorial-cleared signed sum at the specified cutoff. -/
def exactNumerator (q o Y : PTm n) : ZT n :=
  (reciprocalCharacter positiveBody negativeBody).sum Y (pairT Y (pairT q (pairT q o)))

def exactValue (q o Y : PTm n) : PTm n :=
  ofGaussian (code (exactNumerator q o Y) (ZT.ofNat zero)) (Products.fact Y)

/-- Read a positive bound for the exact factorial-cleared signed
numerator as a Gaussian rational norm bound. -/
theorem lower_of_numerator (q o Y B : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (h : Γ ⊢[PRAAx] le (num 3*Products.fact Y+B*(exactNumerator q o Y).neg)
      (B*(exactNumerator q o Y).pos)) :
    Γ ⊢[PRAAx] lower (exactValue q o Y) (num 3) B := by
  let F := Products.fact Y
  let T := exactNumerator q o Y
  have hF : Γ ⊢[PRAAx] le one F := Common.one_le_of_pos (AnalyticNumberTheory.Primes.fact_pos Y)
  let W := code T (ZT.ofNat zero)
  have norm : 𝔞(normSq W) = (𝔞(T.pos)-𝔞(T.neg))^2 := by
    dsimp only [W]
    rw [normSq_code,toZ_def T,ZT.toZ_ofNat,Q.mk_zero,map_zero]
    ring
  refine lower_from_representation _ W F (num 3) B hF hB (ofGaussian_represents _ _ hF) ?_
  refine le_of_comb (sl h ^ 2+𝔞(two*(num 3*F))*sl h) ?_
    (nn_add (nn_pow (nn_sl h) 2) (nn_mul (nn_term _) (nn_sl h)))
  simp only [sl_def,Q.mk_mul,map_mul,norm]
  ipra_simps
  ring

/-- Gaussian norm bound at the same count-dependent cutoff. -/
theorem exact_value_lower_of_count (q o L Y : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hSquare : Γ ⊢[PRAAx] squarePrincipal q o)
    (hL : Γ ⊢[PRAAx] le (succ (half (Totient.phi q))) L) (hY : Γ ⊢[PRAAx] le (num 4 * (L * L)) Y) :
    Γ ⊢[PRAAx] lower (exactValue q o Y) (num 3) (num 8 * L) :=
  lower_of_numerator q o Y (num 8 * L)
    (positive_product _ _ (Common.one_le_succ (num 7)) (le_trans (Common.one_le_succ _) hL))
    (reciprocal_margin_of_count q o L Y hq ho hSquare hL hY)

/-- The real signed margin is also a positive Gaussian norm bound on
the original factorial-cleared rational value. -/
theorem exact_value_lower (q o Y : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hSquare : Γ ⊢[PRAAx] squarePrincipal q o) (hY : Γ ⊢[PRAAx] le (num 4*(q*q)) Y) :
    Γ ⊢[PRAAx] lower (exactValue q o Y) (num 3) (num 8*q) :=
  exact_value_lower_of_count q o q Y hq ho hSquare (half_totient_succ_le (modulus_two_le q o hq ho)) hY

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.GeneratedRealCharacterMargin
