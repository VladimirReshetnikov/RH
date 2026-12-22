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
  signed_negative_unit signed_disjoint signed_carries_units modulus_two_le)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Apply the finite reciprocal margin at every admissible cutoff to
the signed tables of the actual generated ordinal. -/
theorem reciprocal_margin (q o Y : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hSquare : Γ ⊢[PRAAx] squarePrincipal q o) (hY : Γ ⊢[PRAAx] le (num 4*(q*q)) Y) :
    let T := (reciprocalCharacter positiveBody negativeBody).sum Y (pairT Y (pairT q (pairT q o)))
    Γ ⊢[PRAAx] le (num 3*Products.fact Y+num 8*q*T.neg) (num 8*q*T.pos) := by
  have mul := signed_multiplicative q o hq ho hSquare
  have identity := signed_identity q o ho
  have u := signed_negative_unit q o ho
  exact real_char_finite_reciprocal_margin positiveBody negativeBody (modulus_two_le q o hq ho)
    mul.andE₁ mul.andE₂ (signed_disjoint q o) identity.andE₁ identity.andE₂
    u.andE₂.andE₁ u.andE₁ u.andE₂.andE₂.andE₁ u.andE₂.andE₂.andE₂ hY

/-- The fixed dyadic signed evaluator also has the checked lower margin. -/
theorem rounded_margin (q o : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hSquare : Γ ⊢[PRAAx] squarePrincipal q o) :
    let K := realOnePrecision q
    let U := realOneTable positiveBody negativeBody (realOneCutoff q) q K (pairT q o)
    Γ ⊢[PRAAx] le (num 23*pw two K+num 64*q*U.neg) (num 64*q*U.pos) := by
  have carry := signed_carries_units q o ho
  exact real_one_table_margin_from_exact positiveBody negativeBody (Common.one_le_of_pos hq)
    (signed_disjoint q o) carry.andE₁ carry.andE₂ (reciprocal_margin q o _ hq ho hSquare (real_one_cutoff_ge q))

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

/-- The real signed margin is also a positive Gaussian norm bound on
the original factorial-cleared rational value. -/
theorem exact_value_lower (q o Y : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hSquare : Γ ⊢[PRAAx] squarePrincipal q o) (hY : Γ ⊢[PRAAx] le (num 4*(q*q)) Y) :
    Γ ⊢[PRAAx] lower (exactValue q o Y) (num 3) (num 8*q) :=
  lower_of_numerator q o Y (num 8*q)
    (positive_product _ _ (Common.one_le_succ (num 7)) (Common.one_le_of_pos hq))
    (reciprocal_margin q o Y hq ho hSquare hY)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.GeneratedRealCharacterMargin
