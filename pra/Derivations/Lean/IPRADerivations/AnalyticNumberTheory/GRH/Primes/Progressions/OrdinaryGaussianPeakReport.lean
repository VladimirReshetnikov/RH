import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryGaussianPeakWindow

/-! The computed peak keeps the full rate threshold on the window
if the list includes a crossed entry. No equality between the
selected peak and that entry is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 440000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryGaussianRates

open_ipra exports
open LeanProofs.IPRA.Probability.Variance (ad)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem center_excess (C D T x y u v : PTm n)
    (hd : Γ ⊢[PRAAx] le one D) (hc : Γ ⊢[PRAAx] le one C)
    (scale : Γ ⊢[PRAAx] le (num 256*T) C)
    (hx : Γ ⊢[PRAAx] le x (two*D)) (h : Γ ⊢[PRAAx] leads C D x y u v)
    (root : Γ ⊢[PRAAx] lt ((num 8*T+one)*D) ((num 16*T)*u))
    (hy : Γ ⊢[PRAAx] le (num 32*T*v*v) (C*D*D)) :
    Γ ⊢[PRAAx] lt (num 256*T*(two*C*D*D+y*y)+num 10*(two*C*D*D))
      (num 256*T*(two*C*D*x+ad D x*ad D x)+num 128*T*(two*C*D*D)) := by
  unfold leads score at h
  ipra_le 256*𝔞 T*sl h+32*𝔞 C*𝔞 D*sl root+8*sl hy+
    256*𝔞 T*(𝔞 (ad D u)*𝔞 (ad D u)+𝔞 u*𝔞 u+(2*𝔞 D+𝔞 x)*sl hx)+
    4*𝔞 D*𝔞 D*sl scale+32*(𝔞 C*sl hd+sl hc)+31

private theorem peak_lower (T H D R V W x : PTm n)
    (hd : Γ ⊢[PRAAx] le one D) (hr : Γ ⊢[PRAAx] le one R)
    (hw : Γ ⊢[PRAAx] nearPeak (peakScale T H) D R V W x) :
    Γ ⊢[PRAAx] le (num 256*T*V) (num 256*T*W+V) := by
  let C := peakScale T H
  have hc : Γ ⊢[PRAAx] le one C := by
    unfold C peakScale
    ipra_le!
  have hh : Γ ⊢[PRAAx] le (num 1024*T) C := by
    unfold C peakScale
    ipra_le!
  have h := hw.andE₁
  apply Common.mul_cancel_le (Common.one_le_mul _ _
    (Common.one_le_mul _ _ (Common.one_le_mul (num 4) R (by ipra_le!) hr) hc) hd)
  unfold C at hh ⊢
  ipra_le 256*𝔞 T*sl h+1024*𝔞 T*𝔞 R*𝔞 V*𝔞 x+
    𝔞 D*𝔞 V*(4*𝔞 R*sl hh+𝔞 T*(4096*sl hr+3840))

theorem peak_excess (T H D R V W x y u v : PTm n)
    (hd : Γ ⊢[PRAAx] le one D) (hr : Γ ⊢[PRAAx] le one R)
    (hv : Γ ⊢[PRAAx] le one V) (hx : Γ ⊢[PRAAx] le x (two*D))
    (root : Γ ⊢[PRAAx] lt ((num 8*T+one)*D) ((num 16*T)*u))
    (hy : Γ ⊢[PRAAx] le v (H*D)) :
    let C := peakScale T H
    (Γ ⊢[PRAAx] leads C D x y u v) →
    (Γ ⊢[PRAAx] nearPeak C D R V W x) →
    (Γ ⊢[PRAAx] windowExceeds C one V W T D x y) := by
  intro C lead near
  have hi := peak_upper T H D R V W x hd hr hx near
  have lo := peak_lower T H D R V W x hd hr near
  have a : Γ ⊢[PRAAx] le (num 32*T*v*v) (C*D*D) := by
    unfold C peakScale
    ipra_le 32*𝔞 T*(𝔞 H*𝔞 D+𝔞 v)*sl hy+(1+1024*𝔞 T)*𝔞 D*𝔞 D
  have e := center_excess C D T x y u v hd (by unfold C peakScale; ipra_le!)
    (by unfold C peakScale; ipra_le!) hx lead root a
  unfold windowExceeds
  ipra_le 𝔞 V*sl e+sl hv+𝔞 C*𝔞 D*(𝔞 x*sl lo+sl hx*sl hi+2*𝔞 D*𝔞 V)

#print axioms peak_excess

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryGaussianRates
