import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalSupportApproximation
import IPRADerivations.Analysis.Polynomials.RootFinding.Adequacy.GaussianRootScheduleOrder

/-! Specialize the logarithmic guard to the original untwisted
chain coefficient budget M^(3 f m n_m²). -/

set_option autoImplicit false
set_option maxHeartbeats 660000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSupportPower

open_ipra exports
open LeanProofs.IPRA.Analysis
open EffectiveIndexLogarithm (log_le_of_le_two_pow)
open GaussianRootSchedule (binaryLength)
open GaussianRootScheduleOrder (binary_power)
open RationalArgmin (rationalLE)
open TerminalRateCeiling (under)
open TerminalRateMargin (cap)
open TerminalRateProduct (change_scale)
open TerminalRestrictedMass (size)
open TerminalSupportEnvelope (heights)
open TerminalSupportApproximation (close)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def degree (f m N : PTm n) := num 3*f*m*(N*N)

theorem logarithm (M e J Y : PTm n) (hM : Γ ⊢[PRAAx] le one M)
    (hJ : Γ ⊢[PRAAx] le one J) (room : Γ ⊢[PRAAx] le (binaryLength M*e) Y) :
    Γ ⊢[PRAAx] under (pw M e) one J (ZT.ofNat (J*Y)) := by
  have pos := pw_one_le hM e
  have upper : Γ ⊢[PRAAx] le (pw M e) (pw two Y) :=
    le_trans (binary_power M e) (pw_le_pw_exp Common.one_le_two room)
  have start : Γ ⊢[PRAAx] under (pw M e) one one (ZT.ofNat Y*ZT.ofNat one) :=
    .andI (.andI pos (le_refl one)) (log_le_of_le_two_pow _ _ pos upper)
  exact change_scale (le_refl one) hJ start (by
    apply ZT.derive
    simp only [ZT.toZ_mul,ZT.toZ_ofNat,Q.mk_mul,map_mul]
    ring)

theorem cover (v a : PTm 2) (U m i X y B d M f t N J x : PTm n)
    (hJ : Γ ⊢[PRAAx] le one J) (hb : Γ ⊢[PRAAx] le one B) (hM : Γ ⊢[PRAAx] le one M)
    (prec : Γ ⊢[PRAAx] le (two*X*d) B)
    (h : Γ ⊢[PRAAx] close v a U m i X y B d)
    (total : Γ ⊢[PRAAx] le (heights a X y) (pw M (degree f t N)*B))
    (room : Γ ⊢[PRAAx] le (binaryLength M*degree f t N) (pw x (num 60))) :
    Γ ⊢[PRAAx] rationalLE (size U m i X) (cap J (ZT.ofNat (J*succ (succ (pw x (num 60)))))) :=
  TerminalSupportApproximation.cover v a U m i X y B d _ one J _ hJ hb prec h
    (pw_one_le hM _) (le_congr (by ipra_ring) (.eqRefl _) total)
    (logarithm M _ _ _ hM hJ room)

#print axioms logarithm
#print axioms cover

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSupportPower
