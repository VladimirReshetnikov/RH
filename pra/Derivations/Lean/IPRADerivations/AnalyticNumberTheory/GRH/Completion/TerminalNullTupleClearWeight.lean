import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullTupleClearValue

/-! Each active weight is the residue of the input row entry multiplied
by the same denominator and the same prime power. The identity uses
cross multiplication even for entries with nonunit denominators. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at coordinateBody coordinate_body_at)
open Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence sequence_decode)
open RationalSupMetric (numeratorOf denominatorOf rationalCode rationalCode_numerator
  rationalCode_denominator subst_numeratorOf subst_denominatorOf rowDenominator
  inner_quotient_clears rowDenominator_positive)
open RationalNormalForm (denominator_positive)
open RationalArithmetic (represents)
open RationalPrimeValuation (nonzero value value_of_representation)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq')
open LeanProofs.IPRA.Foundations.GapDecision (zabs_congr zabs_ofNat)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem signed_weight_match (p H c W q : PTm n) (a : ZT n)
    (hp : Γ ⊢[PRAAx] prime p)
    (eq : Γ ⊢[PRAAx] ZT.eq (numeratorOf q*ZT.ofNat W) (a*ZT.ofNat (denominatorOf q))) :
    Γ ⊢[PRAAx] matchesJet p H (c*W) (signedWeight (pw p (succ H)) c a) q := by
  let M := pw p (succ H)
  let B := denominatorOf q
  have pos := pw_one_le (le_trans Common.one_le_two hp.andE₁) (succ H)
  have cross := ZT.toZ_eq eq
  have split := natEq (eq_add_of_le pos)
  have e : ZT.toZ Γ (ZT.ofNat (B*signedWeight M c a) - numeratorOf q*ZT.ofNat (c*W)) =
      ZT.toZ Γ (ZT.ofNat (M*(B*c*a.neg))) := by
    change ZT.toZ Γ (numeratorOf q*ZT.ofNat W) = ZT.toZ Γ (a*ZT.ofNat B) at cross
    change Groth.ι (Q.mk Γ M) = Groth.ι (Q.mk Γ (one+monus M one)) at split
    simp only [signedWeight,ZT.toZ_sub,ZT.toZ_mul,ZT.toZ_ofNat,Q.mk_mul,Q.mk_add,map_add,map_mul,
      Q.mk_one,map_one] at cross split ⊢
    simp only [ZT.toZ] at cross ⊢
    linear_combination -Groth.ι (Q.mk Γ c)*cross -
      Groth.ι (Q.mk Γ B)*Groth.ι (Q.mk Γ c)*Groth.ι (Q.mk Γ a.neg)*split
  exact dvd_congr ((zabs_congr e).eqTrans (zabs_ofNat _)).eqSymm
    (dvd_of_eq' (Common.pos_of_one_le pos) (.eqRefl _))

theorem clear_weight_match (p H u Q D X R i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hi : Γ ⊢[PRAAx] lt i (pw D Q))
    (fits : Γ ⊢[PRAAx] tupleFits Q D X i) :
    let m := pw D Q
    let Y := tupleWeights p H u Q D X (clearRow R m)
    Γ ⊢[PRAAx] matchesJet p H (pw p u*rowDenominator R m) (entry Y i) (entry R i) := by
  intro m Y
  have h := clear_represents R m i hi
  unfold represents at h
  ipra_rw [clear_denominator R m i hi] at h using [subst_numeratorOf]
  have hw := (tuple_weights_at p H u Q D X (clearRow R m) i hi fits).eqTrans
    (row_weights_at _ _ _ _ _ _ hi)
  change Γ ⊢[PRAAx] matchesJet p H (pw p u*rowDenominator R m)
    (entry (tupleWeights p H u Q D X (clearRow R m)) i) (entry R i)
  unfold matchesJet
  ipra_rw [hw] using [Foundations.GapDecision.subst_zabs]
  exact signed_weight_match _ _ _ _ _ _ hp h

#print axioms signed_weight_match
#print axioms clear_weight_match

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
