import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPackFold

/-! Reduction of the actual signed determinant in the monic packet.
At each precision all retained permutations are the same and their
signed product terms agree after reduction modulo p. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminant (wordCode)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_zero sel_one)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (count parity parity_cases)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthPrimePrecision (rem_of_multiple_precision)
open HeckeColengthResidueDeterminant (termsData signTerm signBody productBody
  sign_body_at product_body_at residue_determinant_at)
open HeckeColengthResidueSums (coordinateBody coordinate_body_at)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem sign_precision (p q c m s : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hc : Γ ⊢[PRAAx] le one c)
    (mul : Γ ⊢[PRAAx] q ≐ p*c) :
    Γ ⊢[PRAAx] rem (signTerm q m s) p ≐ rem (signTerm p m s) p := by
  have step : Γ ⊢[PRAAx] q ≐ one + (monus p one + p * monus c one) := by
    ipra_alg with [eq_add_of_le hp,eq_add_of_le hc,mul]
  change Γ ⊢[PRAAx] rem (sel (parity m (wordCode m s)) (monus q one) one) p ≐
    rem (sel (parity m (wordCode m s)) (monus p one) one) p
  ipra_rcases parity_cases m (wordCode m s) as pos | neg with [hp,step]
  · exact congrAp2 remF ((sel_zero pos).eqTrans (sel_zero pos).eqSymm) (.eqRefl _)
  · exact (congrAp2 remF ((sel_one neg).eqTrans (Common.monus_of_eq step)) (.eqRefl p)).eqTrans
      ((rem_add_mul' (Common.pos_of_one_le hp)).eqTrans
        (congrAp2 remF (sel_one neg).eqSymm (.eqRefl p)))

def liftDet (p D S H A m : PTm n) :=
  let P := liftPacket p D S H
  det P (liftTensor p D H) (unit P) A m

ipra_subst liftDet

private def detData (p D S H A m : PTm n) :=
  let P := liftPacket p D S H
  termsData (modulus P) (productTable P (liftTensor p D H)) (width P) (unit P) A m

ipra_subst detData

private def body := coordinateBody signBody productBody

private theorem det_body_at (p D S H A m s l : PTm n) :
    Γ ⊢[PRAAx] inst2 body s (pairT (detData p D S H A m) l) ≐
      signTerm (modulus (liftPacket p D S H)) m s * entry (liftTerm p D S H A m s) l := by
  let P := liftPacket p D S H
  let q := modulus P
  let T := productTable P (liftTensor p D H)
  let d := width P
  let U := unit P
  exact (coordinate_body_at signBody productBody (detData p D S H A m) s l).eqTrans
    (congrMul (sign_body_at q T d U A m s)
      (entry_congr (product_body_at q T d U A m s) (.eqRefl l)))

private theorem det_body_reduce (p D S H A m s l : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hD : Γ ⊢[PRAAx] le one D) (hl : Γ ⊢[PRAAx] lt l D) :
    Γ ⊢[PRAAx] rem (inst2 body s (pairT (detData p D S H A m) l)) p ≐
      rem (inst2 body s (pairT (detData p D S zero A m) l)) p := by
  have pos := le_trans Common.one_le_two hp.andE₁
  have sign (L : PTm n) := sign_precision p _ _ m s pos (pw_one_le pos L) (lift_multiple p D S L)
  refine (congrAp2 remF (det_body_at p D S H A m s l) (.eqRefl p)).eqTrans ?_
  refine .eqTrans ?_ (congrAp2 remF (det_body_at p D S zero A m s l).eqSymm (.eqRefl p))
  exact rem_mul_congr (Common.pos_of_one_le pos) ((sign H).eqTrans (sign zero).eqSymm)
    (lift_term_at p D S H A m s l hp hD hl)

private theorem det_sum (p D S H A m l : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hl : Γ ⊢[PRAAx] lt l D) :
    Γ ⊢[PRAAx] rem (entry (liftDet p D S H A m) l) p ≐
      rem (ap2 (sumF body) (count m) (pairT (detData p D S H A m) l)) p := by
  let P := liftPacket p D S H
  let T := productTable P (liftTensor p D H)
  have live := lt_congr (.eqRefl _) (lift_fields p D S H).andE₂.eqSymm hl
  have read := residue_determinant_at (modulus P) T (width P) (unit P) A m l live
  exact (congrAp2 remF read (.eqRefl p)).eqTrans
    (rem_of_multiple_precision _ p _ _ (lift_positive p D S H hp)
      (le_trans Common.one_le_two hp.andE₁) (lift_multiple p D S H))

/-- Every coordinate of the determinant reduces to its value at
precision one, with the input matrix kept fixed. -/
theorem lift_det_at (p D S H A m l : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hD : Γ ⊢[PRAAx] le one D) (hl : Γ ⊢[PRAAx] lt l D) :
    Γ ⊢[PRAAx] rem (entry (liftDet p D S H A m) l) p ≐
      rem (entry (liftDet p D S zero A m) l) p := by
  refine (det_sum p D S H A m l hp hl).eqTrans ?_
  refine .eqTrans ?_ (det_sum p D S zero A m l hp hl).eqSymm
  apply rem_sum_congr body body _ _ (count m) (Common.pos_of_one_le
    (le_trans Common.one_le_two hp.andE₁))
  ipra_enter [_hs] with [hp,hD,hl] using [Fermat.subst_prime]
  exact det_body_reduce _ _ _ _ _ _ _ _ hp hD hl

#print axioms lift_det_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
