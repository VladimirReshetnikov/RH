import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalQuadraticRamification
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSliceTower

/-! # Tracking ramification through a tower of cyclotomic factors

Each new prime supplies its own slice. Slices at larger primes survive the
extension because the new factor has good reduction at all of them. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 34000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph.TraceOrder

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.FactorVector (prime_dvd_pw)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalQuadratic (certificate certificate_valid ramified_factor)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A : TraceOrder n} {p q m s e limit c d : PTm n}

theorem Tower.adjoin_with_slice (base : Tower Γ A limit)
    (hp : Γ ⊢[PRAAx] prime p) (small : Γ ⊢[PRAAx] lt p limit)
    (hm : Γ ⊢[PRAAx] le two m) (size : Γ ⊢[PRAAx] p ≐ succ m)
    (stride : Γ ⊢[PRAAx] s ≐ pw p e) :
    Tower Γ ((cyclotomic p m s).tensor A) p ∧ HasSlice Γ ((cyclotomic p m s).tensor A) p :=
  ⟨base.adjoin_prime hp small hm size stride, base.prime_slice hp small hm size stride⟩

theorem HasSlice.adjoin_smaller (r : HasSlice Γ A p) (m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] prime q) (small : Γ ⊢[PRAAx] lt q p)
    (size : Γ ⊢[PRAAx] q ≐ succ m) (stride : Γ ⊢[PRAAx] s ≐ pw q e) :
    HasSlice Γ ((cyclotomic q m s).tensor A) p := by
  have pos := le_trans Common.one_le_two hq.andE₁
  have hs := le_congr (.eqRefl _) stride.eqSymm (pw_one_le pos e)
  have good := cyclotomic_power_good m e hp (Common.not_dvd_of_lt pos small)
  refine r.adjoin hp (cyclotomic_valid hs hq.andE₁ (size.eqTrans (succ_eq_add_one m))) ?_
  refine .andI (cyclotomic_frame q m s) (.impI (good.andE₂.wk.impE ?_))
  exact dvd_congr (congrMul (.eqRefl q) stride.wk) Prf.hyp0

theorem HasSlice.adjoin_binary (r : HasSlice Γ A p) (a : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (odd : Γ ⊢[PRAAx] lt two p) :
    HasSlice Γ ((binary a).tensor A) p := by
  have away := Common.not_dvd_of_lt Common.one_le_two odd
  exact r.adjoin hp (binary_marked a).andE₁
    (.andI (binary_frame a) (.impI (away.wk.impE (prime_dvd_pw hp.wk .hyp0))))

theorem HasSlice.quadratic_right (hd : Γ ⊢[PRAAx] prime d)
    (disc : Γ ⊢[PRAAx] d+one ≐ two*two*c)
    (v : Γ ⊢[PRAAx] A.valid) (g : Γ ⊢[PRAAx] A.goodAt d) :
    HasSlice Γ (A.tensor (certificate c d)) d :=
  HasSlice.right (A := A) (B := certificate c d) hd v (certificate_valid disc) g rfl
    (ramified_factor hd disc)

#print axioms Tower.adjoin_with_slice
#print axioms HasSlice.adjoin_smaller
#print axioms HasSlice.adjoin_binary
#print axioms HasSlice.quadratic_right

end LeanProofs.IPRA.Analysis.RationalMetricGraph.TraceOrder
