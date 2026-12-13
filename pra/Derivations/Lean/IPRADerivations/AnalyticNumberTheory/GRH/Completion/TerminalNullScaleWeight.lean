import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullTuplePadding
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullTupleSum

/-! Raising the shift by one multiplies every signed weight by p, including
the padded rows. Reducing the weight before forming a summand gives the
same identity modulo the fixed packet modulus. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open Primes (prime)
open HeckeColengthResidueSums (coordinateBody)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem row_weight_shift (p H u R L i : PTm n) (hi : Γ ⊢[PRAAx] lt i L) :
    Γ ⊢[PRAAx] entry (rowWeights p H (succ u) R L) i ≐ p * entry (rowWeights p H u R L) i := by
  refine (row_weights_at _ _ _ _ _ _ hi).eqTrans (Prf.eqTrans ?_
    (congrMul (.eqRefl p) (row_weights_at p H u R L i hi).eqSymm))
  unfold signedWeight
  refine (congrMul (pw_succ p u) (.eqRefl _)).eqTrans ?_
  ipra_ring

theorem tuple_summand_shift (p F S H Q R T L u l w : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hw : Γ ⊢[PRAAx] lt w L) :
    let q := pw p (succ H)
    let f := coordinateBody tupleWeight tupleBody
    let x := fun t => pairT (tupleData p F S H Q (rowWeights p H t R L) T) l
    Γ ⊢[PRAAx] rem (inst2 f w (x (succ u))) q ≐ rem (p * inst2 f w (x u)) q := by
  intro q f x
  have pos := Common.pos_of_one_le (pw_one_le (le_trans Common.one_le_two hp.andE₁) (succ H))
  have step := row_weight_shift p H u R L w hw
  have read (t : PTm n) := tuple_summand (Γ := Γ) p F S H Q (rowWeights p H t R L) T l w
  refine (congrAp2 remF (read (succ u)) (.eqRefl _)).eqTrans (Prf.eqTrans ?_
    (congrAp2 remF (congrMul (.eqRefl p) (read u).eqSymm) (.eqRefl _)))
  have weight := (rem_rem' _ pos).eqTrans ((congrAp2 remF step (.eqRefl _)).eqTrans
    (rem_mul_congr pos (.eqRefl (rem p q)) (rem_rem' _ pos).eqSymm))
  exact (rem_mul_congr pos weight (.eqRefl _)).eqTrans (congrAp2 remF (mul_assoc _ _ _) (.eqRefl _))

#print axioms row_weight_shift
#print axioms tuple_summand_shift

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
