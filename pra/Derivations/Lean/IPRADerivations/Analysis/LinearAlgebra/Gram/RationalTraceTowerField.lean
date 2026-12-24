import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalQuadraticField
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceBinaryOrbit
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceCyclotomicCycles
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceGoodPrime
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Mobius.Mobius

/-! # Adjoining prime-power cyclotomic factors in decreasing prime order

An integral trace order with good reduction below a given prime can
be extended by a smaller prime-power factor. Each step supplies the
field proof and preserves good reduction at the primes still to come. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph.TraceOrder

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Mobius (not_dvd_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_le)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Proofs needed to adjoin any smaller prime-power factor in the same context. -/
structure Tower (Γ : List (Fm PTm n)) (A : TraceOrder n) (limit : PTm n) : Prop where
  valid : Γ ⊢[PRAAx] A.valid
  field : Γ ⊢[PRAAx] A.field
  unit : ∀ {p : PTm n}, (Γ ⊢[PRAAx] prime p) → (Γ ⊢[PRAAx] A.unitBound p)
  good : ∀ {p : PTm n}, (Γ ⊢[PRAAx] prime p) → (Γ ⊢[PRAAx] lt p limit) → (Γ ⊢[PRAAx] A.goodAt p)

namespace Tower

variable {A : TraceOrder n} {limit p m s e c d x y z t : PTm n}

theorem quadratic (hd : Γ ⊢[PRAAx] prime d)
    (v : Γ ⊢[PRAAx] (RationalQuadratic.tables c d x y z t).valid) :
    Tower Γ (RationalQuadratic.tables c d x y z t) d := by
  refine ⟨v, RationalQuadratic.field (c := c) (d := d) (x := x) (y := y) (z := z) (t := t) v, ?_, ?_⟩
  · intro p hp
    exact unit_standard hp v.andE₁ rfl
  · intro p hp small
    exact quadratic_good c x y z t (not_dvd_prime hp hd (Common.ne_of_lt small))

theorem adjoin_of_cycles (base : Tower Γ A limit)
    (hp : Γ ⊢[PRAAx] prime p) (small : Γ ⊢[PRAAx] lt p limit)
    (hm : Γ ⊢[PRAAx] le two m) (size : Γ ⊢[PRAAx] p ≐ succ m)
    (stride : Γ ⊢[PRAAx] s ≐ pw p e)
    (tests : Γ ⊢[PRAAx] (cyclotomic p m s).cycleTests p s) :
    Tower Γ ((cyclotomic p m s).tensor A) p := by
  have hs := le_congr (.eqRefl _) stride.eqSymm (pw_one_le (le_trans Common.one_le_two hp.andE₁) e)
  have v := cyclotomic_valid hs hp.andE₁ (size.eqTrans (succ_eq_add_one m))
  have red := reduced hp base.valid (base.good hp small)
  have res := cyclotomic_residues hp hm size hs base.valid (base.unit hp) red tests
  refine ⟨tensor_valid v base.valid, tensor_field hp v base.valid rfl base.field res, ?_, ?_⟩
  · intro q hq
    exact unit_extend hq v base.valid rfl (base.unit hq)
  · intro q hq hqp
    refine tensor_good hq ?_ (base.good hq (Order.lt_trans hqp small))
    have away := not_dvd_prime hq hp (Common.ne_of_lt hqp)
    have good := cyclotomic_power_good m e hq away
    refine .andI (cyclotomic_frame p m s) (.impI (good.andE₂.wk.impE ?_))
    exact dvd_congr (congrMul (.eqRefl p) stride.wk) Prf.hyp0

theorem adjoin_prime (base : Tower Γ A limit)
    (hp : Γ ⊢[PRAAx] prime p) (small : Γ ⊢[PRAAx] lt p limit)
    (hm : Γ ⊢[PRAAx] le two m) (size : Γ ⊢[PRAAx] p ≐ succ m)
    (stride : Γ ⊢[PRAAx] s ≐ pw p e) :
    Tower Γ ((cyclotomic p m s).tensor A) p :=
  base.adjoin_of_cycles hp small hm size stride (prime_cycles hp hm size stride)

theorem adjoin_odd (base : Tower Γ A limit) (a : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (small : Γ ⊢[PRAAx] lt p limit)
    (odd : Γ ⊢[PRAAx] lt two p) :
    Tower Γ ((cyclotomic p (pred p) (pw p a)).tensor A) p := by
  have size := Common.pos_of_two_le hp.andE₁
  have hm := Common.le_of_lt_succ (lt_congr (.eqRefl _) size odd)
  exact base.adjoin_prime (e := a) hp small hm size (.eqRefl _)

/-- A numeral prime needs only a finite Pascal row check. -/
theorem adjoin (base : Tower Γ A limit) (k : ℕ) (hk : 2 ≤ k)
    (hp : Γ ⊢[PRAAx] prime (num (k+1))) (small : Γ ⊢[PRAAx] lt (num (k+1)) limit)
    (stride : Γ ⊢[PRAAx] s ≐ pw (num (k+1)) e)
    (check : RationalPascal.row (k+1) k = List.replicate (k+1) 1) :
    Tower Γ ((cyclotomic (num (k+1)) (num k) s).tensor A) (num (k+1)) :=
  base.adjoin_of_cycles hp small (num_le hk) (.eqRefl _) stride
    (cyclotomic_cycles hk hp stride check)

theorem binary_field (base : Tower Γ A limit) (a : PTm n)
    (hp : Γ ⊢[PRAAx] prime two) (small : Γ ⊢[PRAAx] lt two limit) :
    Γ ⊢[PRAAx] ((binary a).tensor A).field :=
  tensor_field hp (binary_marked a).andE₁ base.valid rfl base.field
    (binary_residues hp base.valid (base.unit hp) (reduced hp base.valid (base.good hp small))
      (binary_cycles a hp))

#print axioms quadratic
#print axioms adjoin_of_cycles
#print axioms adjoin_prime
#print axioms adjoin_odd
#print axioms adjoin
#print axioms binary_field

end Tower

end LeanProofs.IPRA.Analysis.RationalMetricGraph.TraceOrder
