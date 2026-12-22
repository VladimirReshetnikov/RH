import IPRADerivations.AnalyticNumberTheory.Riemann.BinaryLogarithmBounds
import IPRADerivations.Foundations.DyadicGain

/-! # A strict digit bound for the square of a dyadically bounded number

If b uses at most 1 + a times a power of the binary length of N
bits, doubling that bound covers b². Any base p ≥ 2 works. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.BinaryLogarithm

open_ipra
open GRH (blog pw_blog_le)
open LeanProofs.IPRA.Foundations.DyadicGain (amplitude_reserve)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N p b : PTm n}

theorem succ_blog_le_self (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] le (succ (blog N)) N :=
  le_trans (amplitude_reserve (blog N)) (pw_blog_le hN)

theorem square_lt_of_window (a k e : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hp : Γ ⊢[PRAAx] le two p)
    (scale : Γ ⊢[PRAAx] le (two*succ a) (pw N e))
    (window : Γ ⊢[PRAAx] lt b (pw two (succ (a*pw (succ (blog N)) k)))) :
    Γ ⊢[PRAAx] lt (b*b) (pw p (pw N (e+k))) := by
  let j := succ (a*pw (succ (blog N)) k)
  have bits : Γ ⊢[PRAAx] le (two*j) (pw N (e+k)) := by
    have grow := pw_le_pw k (succ_blog_le_self hN)
    refine le_congr (.eqRefl _) (pw_add N e k).eqSymm ?_
    ipra_le [j] 𝔞 (pw N k)*sl scale + 𝔞 (two*a)*sl grow + 𝔞 two*sl (pw_one_le hN k)
  have sq := lt_congr (Common.pw_two b) (Common.pw_two (pw two j)) (Common.pw_lt_pw one window)
  exact lt_of_lt_of_le (lt_congr (.eqRefl _) (Common.pw_double two j).eqSymm sq)
    (le_trans (pw_le_pw_exp Common.one_le_two bits) (pw_le_pw _ hp))

#print axioms succ_blog_le_self
#print axioms square_lt_of_window

end LeanProofs.IPRA.AnalyticNumberTheory.BinaryLogarithm
