import IPRADerivations.DiophantineNumberTheory.QuadraticTraceDigit
import IPRADerivations.Foundations.SignedRowCongruence

/-! # Independence of the trace digit from column representatives

Two pairs of columns may be encoded by different programs with
different parameters. Agreement on the entries used by the matrix
suffices for equality of the computed trace digits. -/

set_option autoImplicit false
set_option maxHeartbeats 780000

namespace LeanProofs.IPRA.DiophantineNumberTheory.QuadraticTracePairing

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst readDigit [SignedEuclidean.subst_remainder,subst_numerator,quo,subst_ap2]

theorem numerator_congr (R a b c d : ZB) (N p t x y u v : PTm n)
    (hx : Γ ⊢[PRAAx] ZB.sameOn a c N x u)
    (hb : Γ ⊢[PRAAx] ZB.sameOn b d N x u)
    (hy : Γ ⊢[PRAAx] ZB.sameOn a c N y v)
    (hd : Γ ⊢[PRAAx] ZB.sameOn b d N y v) :
    Γ ⊢[PRAAx] ZT.eq (numerator R a b N p t x y) (numerator R c d N p t u v) := by
  have ha := ZB.action_congr R a c N p x u hx
  have he := ZB.action_congr R b d N p y v hd
  apply ZT.derive
  simp only [numerator,ZT.toZ_add,ZT.toZ_mul]
  rw [ZT.toZ_eq (ZB.dot_sameOn ha hy),ZT.toZ_eq (ZB.dot_sameOn ha hd),
    ZT.toZ_eq (ZB.dot_sameOn hb he)]

theorem readDigit_congr (R a b c d : ZB) (N p P t m x y u v : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hm : Γ ⊢[PRAAx] le one m)
    (hx : Γ ⊢[PRAAx] ZB.sameOn a c N x u)
    (hb : Γ ⊢[PRAAx] ZB.sameOn b d N x u)
    (hy : Γ ⊢[PRAAx] ZB.sameOn a c N y v)
    (hd : Γ ⊢[PRAAx] ZB.sameOn b d N y v) :
    Γ ⊢[PRAAx] readDigit R a b N p P t m x y ≐ readDigit R c d N p P t m u v := by
  have pos := Common.one_le_mul (P*P) m (Common.one_le_mul P P hp hp) hm
  have e := numerator_congr R a b c d N p t x y u v hx hb hy hd
  exact congrAp2 quoF (SignedEuclidean.remainder_congr pos e) (.eqRefl _)

#print axioms numerator_congr
#print axioms readDigit_congr

end LeanProofs.IPRA.DiophantineNumberTheory.QuadraticTracePairing
