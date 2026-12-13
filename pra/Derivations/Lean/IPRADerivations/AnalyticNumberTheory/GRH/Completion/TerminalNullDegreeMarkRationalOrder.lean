import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullDegreeMarkRational

/-! Every live entry in an ascending rational order buffer descends from
the marked monomials of the two inputs. At a homogeneous read index this
forces the decoded total degree. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.DegreeMark

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open RationalPolynomialPowers (powerPrefix power subst_powerPrefix)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open MinorSubst (orderCoefficient digitTotal)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem rational_constant (c d U : PTm n) : Γ ⊢[PRAAx] rationalSupport c zero d U := by
  unfold rationalSupport
  ipra_enter [he,_live] using [subst_entry,subst_scalarZero,subst_regular]
  ipra_rw [le_antisymm (Common.le_of_lt_succ he) (zero_le _)] using [subst_regular]
  exact regular_zero _ _

theorem rational_power_step (P H d U K j : PTm n) (h : Γ ⊢[PRAAx] rationalSupport P H d U)
    (hj : Γ ⊢[PRAAx] lt j K)
    (prev : Γ ⊢[PRAAx] rationalSupport (powerPrefix P H K j) (j*H) d U) :
    Γ ⊢[PRAAx] rationalSupport (powerPrefix P H K (succ j)) (succ j*H) d U := by
  have width : Γ ⊢[PRAAx] succ j*H ≐ j*H+H := by ipra_ring
  ipra_rw [RationalPolynomialPowers.prefix_succ P H K j hj,width] using [subst_rationalSupport]
  exact rational_product _ _ _ _ _ _ prev h

theorem rational_power_prefix (P H d U K j : PTm n)
    (h : Γ ⊢[PRAAx] rationalSupport P H d U) (hj : Γ ⊢[PRAAx] le j K) :
    Γ ⊢[PRAAx] rationalSupport (powerPrefix P H K j) (j*H) d U := by
  ipra_binduct_upto j using [subst_rationalSupport,subst_powerPrefix]
  · ipra_rw [zero_mul H] using [subst_rationalSupport]
    exact rational_constant _ _ _
  · ipra_step [ih,hi] with [h,hj] using [subst_rationalSupport,subst_powerPrefix]
    exact rational_power_step _ _ _ _ _ _ h (le_trans hi hj) ih

theorem rational_power (P H d U K : PTm n) (h : Γ ⊢[PRAAx] rationalSupport P H d U) :
    Γ ⊢[PRAAx] rationalSupport (power P H K) (K*H) d U :=
  rational_power_prefix _ _ _ _ _ _ h (le_refl _)

theorem rational_order (W A N d U k h : PTm n)
    (hw : Γ ⊢[PRAAx] rationalSupport W N d U) (ha : Γ ⊢[PRAAx] rationalSupport A N d U)
    (live : Γ ⊢[PRAAx] neg (orderCoefficient W A N k h ≐ scalarZero)) :
    Γ ⊢[PRAAx] regular d U k :=
  rational_coefficient _ _ _ _ _ _ _ hw (rational_power _ _ _ _ _ ha) live

theorem rational_order_degree (W A N d U i h : PTm n)
    (hw : Γ ⊢[PRAAx] rationalSupport W N d U) (ha : Γ ⊢[PRAAx] rationalSupport A N d U)
    (hi : Γ ⊢[PRAAx] lt i (pw (succ d) U))
    (live : Γ ⊢[PRAAx] neg (orderCoefficient W A N (readIndex d U i) h ≐ scalarZero)) :
    Γ ⊢[PRAAx] digitTotal (succ d) U i ≐ d :=
  (marked_word _ _ _ _ hi ((rational_order _ _ _ _ _ _ _ hw ha live).impE
    (read_below _ _ _ hi))).andE₂

theorem rational_order_zero (W A N d U i h : PTm n)
    (hw : Γ ⊢[PRAAx] rationalSupport W N d U) (ha : Γ ⊢[PRAAx] rationalSupport A N d U)
    (hi : Γ ⊢[PRAAx] lt i (pw (succ d) U)) (off : Γ ⊢[PRAAx] neg (digitTotal (succ d) U i ≐ d)) :
    Γ ⊢[PRAAx] orderCoefficient W A N (readIndex d U i) h ≐ scalarZero := by
  ipra_cases (eq_or_ne (orderCoefficient W A N (readIndex d U i) h) scalarZero)
    as [z,live] with [hw,ha,hi,off]
  · exact z
  · exact .botE _ (off.impE (rational_order_degree _ _ _ _ _ _ _ hw ha hi live))

#print axioms rational_constant
#print axioms rational_power_step
#print axioms rational_power_prefix
#print axioms rational_power
#print axioms rational_order
#print axioms rational_order_degree
#print axioms rational_order_zero

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.DegreeMark
