import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullTwistUnique
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMonomialDeterminant

/-! The lifted determinant at an arbitrary radix above one is the
signed sum of the corresponding paired addresses. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminant (wordCode subst_wordCode)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (count subst_count)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable subst_productTable)
open HeckeColengthResidueDeterminant (signTerm subst_signTerm residue_determinant_as_signed_sum_at)
open TerminalFillingPolynomialMinor (termAddress term_address_as_label_power_sum selectedLabelWord)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueUnitSearch (coordinateVector coordinate_vector_at)
open TerminalBorderingSelectedLabel (pairedPrefix subst_pairedPrefix)
open SourceCoefficientReductionPivotDigits (word_label_range)
open SourceCoefficientReductionPivotLayout (rowLabelsBelow subst_rowLabelsBelow)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem twist_lift_term (p F S H J E R b m s N : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le (pw p J * pw b N) F)
    (hb : Γ ⊢[PRAAx] le two b) (paired : Γ ⊢[PRAAx] pairedPrefix E R m)
    (below : Γ ⊢[PRAAx] rowLabelsBelow R m N) :
    Γ ⊢[PRAAx] liftTerm p F S H (monomialMatrix p F J b E m) m s ≐
      coordinateVector F (pw p J * termAddress E b m (wordCode m s) m) := by
  let W := wordCode m s
  let A := selectedLabelWord E m W m
  have labels := word_label_range E R m W N paired below
  have addr := twist_address_lt E R b m W N hb paired labels
  have pos := pw_one_le (le_trans Common.one_le_two hp.andE₁) J
  have low := lt_of_lt_of_le (Order.mul_lt_mul_left pos addr) hF
  have e := (kronecker_word p J b A m N labels).eqTrans
    (congrMul (.eqRefl _) (term_address_as_label_power_sum E b m W m).eqSymm)
  refine (monomial_lift_term p F S H J b E m s).eqTrans ?_
  exact (label_product kroneckerBody p F S H A _ m hp (lt_congr e.eqSymm (.eqRefl _) low)).eqTrans
    (monomial_congr F e)

theorem twist_det_at (p F S H J E R b m N l : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le (pw p J * pw b N) F)
    (hb : Γ ⊢[PRAAx] le two b) (paired : Γ ⊢[PRAAx] pairedPrefix E R m)
    (below : Γ ⊢[PRAAx] rowLabelsBelow R m N)
    (hl : Γ ⊢[PRAAx] lt l F) :
    let q := pw p (succ H)
    Γ ⊢[PRAAx] entry (liftDet p F S H (monomialMatrix p F J b E m) m) l ≐
      rem (addressSum q (pw p J) E b m l) q := by
  intro q
  let P := liftPacket p F S H
  let A := monomialMatrix p F J b E m
  have fields := lift_fields (Γ := Γ) p F S H
  have live := lt_congr (.eqRefl _) fields.andE₂.eqSymm hl
  refine .eqTrans ?_ (congrAp2 remF (.eqRefl _) fields.andE₁)
  apply residue_determinant_as_signed_sum_at signedAddressBody (modulus P)
    (productTable P (liftTensor p F H)) (width P) (unit P) A m l
    (addressParams q (pw p J) E b m l) live
  dsimp only [A,P,q]
  ipra_enter [hs] with [hp,hF,hb,paired,below,hl] using [Fermat.subst_prime,subst_pairedPrefix,
    subst_rowLabelsBelow,
    subst_count,subst_addressParams,subst_monomialMatrix,subst_liftPacket,subst_liftTensor,
    subst_productTable,subst_unit,width,modulus]
  ipra_scope s sh Δ shifting [p,F,S,H,J,E,R,b,m,N,l]
  have term := (entry_congr (twist_lift_term p' F' S' H' J' E' R' b' m' s N' hp hF hb paired below)
    (.eqRefl l')).eqTrans (coordinate_vector_at _ _ _ hl)
  have sign : Δ ⊢[PRAAx] signTerm (pw p' (succ H')) m' s ≐
      signTerm (modulus (liftPacket p' F' S' H')) m' s := by
    ipra_rw [(lift_fields (Γ := Δ) p' F' S' H').andE₁] using [subst_signTerm]
  exact (signed_address_at _ _ _ _ _ _ _).eqTrans (congrMul sign term.eqSymm)

#print axioms twist_lift_term
#print axioms twist_det_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
