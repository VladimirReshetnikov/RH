import IPRADerivations.Analysis.LinearAlgebra.Gram.QuadraticGramAgreement
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicGramTable
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicPrincipalQuotient
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Order

/-! # What the principal index records for a short frame

The index compares the rational blocks of the two Gram images and
the local transition. The criterion does not mention the signed
integer representation used internally by the label. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 50000

namespace LeanProofs.IPRA.Analysis.CyclotomicFrame

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Foundations.BoundedSyntax (onRows)
open LeanProofs.IPRA.QBody (unitDual)
open RationalMatrixTraceAndProjectors (matTrace)
open RationalProjectedEnergy (gramArray translatedArray shortFrame subst_shortFrame
  gram_agreement_iff equalBlocks)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem short_frame_at (Y V mask : PTm 2) (N H P U E x i : PTm n)
    (a : Γ ⊢[PRAAx] shortFrames Y V mask N H P U E x)
    (hi : Γ ⊢[PRAAx] lt i N) (ai : Γ ⊢[PRAAx] neg (inst2 mask i (gramArgs H P U x) ≐ zero)) :
    Γ ⊢[PRAAx] shortFrame Y V H U (two*phi P) E x i := by
  ipra_elim a at i with [hi,ai] using [shortFrames,onRows,subst_shortFrame,subst_inst2,subst_gramArgs,phi]

theorem gram_index_iff (Y V : PTm 2) (A B : QBody) (F mask : PTm 2)
    (N T H P U K E w b x i j : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hk : Γ ⊢[PRAAx] le one K)
    (d : Γ ⊢[PRAAx] unitDual H (two*phi P))
    (ht : Γ ⊢[PRAAx] matTrace H (two*phi P) ≐ natCode w)
    (cap : Γ ⊢[PRAAx] le (E*(E*((U*(two*phi P))*(U*w)))) (b*b))
    (a : Γ ⊢[PRAAx] shortFrames Y V mask N H P U E x)
    (l : Γ ⊢[PRAAx] leftActions A B F mask N T P U K (gramArgs H P U x))
    (hi : Γ ⊢[PRAAx] lt i N) (ai : Γ ⊢[PRAAx] neg (inst2 mask i (gramArgs H P U x) ≐ zero))
    (hj : Γ ⊢[PRAAx] lt j N) (aj : Γ ⊢[PRAAx] neg (inst2 mask j (gramArgs H P U x) ≐ zero)) :
    let z := gramArgs H P U x
    let idx := principalIndex (gramArray Y) (translatedArray Y V) A F mask N P U K b z
    Γ ⊢[PRAAx] Fm.iff (idx i ≐ idx j)
      (equalBlocks Y V H U (two*phi P) x i j ⋏ principal B A F T P U K z i j) := by
  have hf := AnalyticNumberTheory.Order.phi_positive hp
  have e := gram_table_energy Y V mask N H P U E w b x d ht hf cap a
  have s := short_pairs_of_energy _ _ mask N H P U b _ d e
  have inv := invertible_of_left A B F mask N T P U K _ l
  have m := principal_index_iff _ _ A B F mask N T P U K b _ i j hp hk s inv hi ai hj aj
  have r := gram_agreement_iff Y V H U _ E x i j hf
    (short_frame_at Y V mask N H P U E x i a hi ai)
    (short_frame_at Y V mask N H P U E x j a hj aj)
  exact m.iffTrans (.iffAnd r (.iffRefl _))

#print axioms short_frame_at
#print axioms gram_index_iff

end LeanProofs.IPRA.Analysis.CyclotomicFrame
