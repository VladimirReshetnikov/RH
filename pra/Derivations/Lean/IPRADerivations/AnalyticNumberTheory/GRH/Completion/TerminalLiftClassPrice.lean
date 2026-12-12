import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftLogPrice
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalSupportPower

/-! For the original cardinality allowance x^30 the simpler dyadic
class bound suffices. The last residual costs two additional units
in the logarithm, independently of the sign of the branching term. -/

set_option autoImplicit false
set_option maxHeartbeats 510000
set_option maxRecDepth 6600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftKernel.Program

open_ipra exports
open LeanProofs.IPRA.Analysis
open EffectiveIndexLogarithm (log_le_of_le_two_pow log_two_le_one)
open TerminalLiftProduct (upper lower)
open TerminalLiftTuple (small)
open TerminalRateBudget (scale scale_positive)
open TerminalRateCeiling (under top bottom)
open TerminalRateProduct (product change_scale)

variable {n : ℕ} {Γ : List (Fm PTm n)} (s : Program)

def classes (X : PTm n) := pw two (pw X (PTm.num 30))
def charge (J : PTm n) (a : ZT n) := ZT.ofNat J+ZT.ofNat J+a
def perClass (J X : PTm n) := ZT.ofNat (J*pw X (PTm.num 30))

theorem radix_price (J X : PTm n) (hj : Γ ⊢[PRAAx] le one J) :
    Γ ⊢[PRAAx] under (classes X) one J (perClass J X) := by
  have hp := pw_one_le (Γ := Γ) Common.one_le_two (pw X (PTm.num 30))
  have init : Γ ⊢[PRAAx] under (classes X) one one (ZT.ofNat (pw X (PTm.num 30))*ZT.ofNat one) :=
    .andI (.andI hp (le_refl one)) (log_le_of_le_two_pow _ _ hp (le_refl _))
  exact change_scale (le_refl one) hj init (by
    apply ZT.derive
    simp only [perClass,ZT.toZ_mul,ZT.toZ_ofNat,Q.mk_mul,map_mul]
    ring)

theorem four (P Q J : PTm n) (a : ZT n) (hj : Γ ⊢[PRAAx] le one J)
    (h : Γ ⊢[PRAAx] under P Q J a) :
    Γ ⊢[PRAAx] under (PTm.num 4*P) Q J (charge J a) := by
  have init : Γ ⊢[PRAAx] under two one one (ZT.ofNat one) :=
    .andI (.andI Common.one_le_two (le_refl one)) log_two_le_one
  have dbl : Γ ⊢[PRAAx] under two one J (ZT.ofNat J) :=
    change_scale (le_refl one) hj init (by
      apply ZT.derive
      simp only [ZT.toZ_mul,ZT.toZ_ofNat]
      ring)
  have p := product hj (product hj dbl dbl) h
  have e : Γ ⊢[PRAAx] two*two ≐ PTm.num 4 := by ipra_ring
  ipra_rw [e,one_mul one,one_mul Q] at p using [under]
  exact p

def balance (k D u Y X : PTm 1) (C a : ZT 1) :=
  let J := scale D u
  allowance D u Y C-charge J a-ZT.ofNat k*perClass J X-ZT.ofNat k*perClass J X

theorem source_price {Δ : List (Fm PTm 1)} (I H x k P Q X D u Y : PTm 1) (C a : ZT 1)
    (hd : Δ ⊢[PRAAx] le one D)
    (hc : Δ ⊢[PRAAx] small s.radix x k (classes X))
    (hb : Δ ⊢[PRAAx] under P Q (scale D u) a)
    (hl : Δ ⊢[PRAAx] under (upper s.num I k x) (lower s.den H k x) (scale D u)
      (balance k D u Y X C a)) :
    Δ ⊢[PRAAx] s.price I H x k P Q
      (top (scale D u) (allowance D u Y C)) (bottom (scale D u) (allowance D u Y C)) :=
  s.at_allowance I H x k P Q (classes X) D u Y (charge (scale D u) a) (perClass (scale D u) X)
    C hd hc (radix_price _ X (scale_positive D u hd)) (four _ _ _ _ (scale_positive D u hd) hb) hl

theorem source_ceiling {Δ : List (Fm PTm 1)} (I H x k X D u Y : PTm 1) (C a : ZT 1)
    (hd : Δ ⊢[PRAAx] le one D)
    (hc : Δ ⊢[PRAAx] small s.radix x k (classes X))
    (hl : Δ ⊢[PRAAx] under (upper s.num I k x) (lower s.den H k x) (scale D u)
      (balance k D u Y X C (a+ZT.ofNat one))) :
    Δ ⊢[PRAAx] s.price I H x k (top (scale D u) a) (bottom (scale D u) a)
      (top (scale D u) (allowance D u Y C)) (bottom (scale D u) (allowance D u Y C)) :=
  s.source_price I H x k _ _ X D u Y C _ hd hc
    (TerminalRateCeiling.paid _ a (scale_positive D u hd)) hl

#print axioms radix_price
#print axioms four
#print axioms source_price
#print axioms source_ceiling

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftKernel.Program
