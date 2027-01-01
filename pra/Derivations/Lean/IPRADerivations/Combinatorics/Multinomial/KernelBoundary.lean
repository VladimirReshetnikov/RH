import IPRADerivations.Combinatorics.Multinomial.KernelStep
import IPRADerivations.Combinatorics.Multinomial.Axis

/-! # The constant term and zero tails of the multinomial kernel

An expansion can use a fixed width throughout the induction on
degree. Even a row shifted by a place value is zero beyond this
width whenever there is room for the next degree. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Combinatorics.Multinomial

open_ipra
open LeanProofs.IPRA.Foundations.KroneckerDegrees
  (word subst_word word_zero word_bound subst_decode)
open LeanProofs.IPRA.Foundations.KroneckerEncoding (digit_bound)
open private exponent_body_at from IPRADerivations.Foundations.KroneckerSubstitution

variable {n : ℕ} {Γ : List (Fm PTm n)} {T N e t v : PTm n}

theorem word_empty (w : Γ ⊢[PRAAx] word T N e zero) : Γ ⊢[PRAAx] e ≐ zero := by
  refine w.andE₁.eqSymm.eqTrans ?_
  apply sum_zero_of_bounded
  ipra_enter [hi] with [w] using [subst_word,subst_decode]
  exact (exponent_body_at _ _ _).eqTrans
    (mul_eq_zero_of_left (le_antisymm (digit_bound _ _ _ _ _ w hi) (zero_le _)))

theorem kernel_origin (T N : PTm n) : Γ ⊢[PRAAx] kernelWeight T N zero zero ≐ one :=
  (kernel_on (word_zero T N)).eqTrans ((multinomial_empty _ _).impE (word_zero T N).andE₂)

theorem kernel_initial (T N e : PTm n) :
    Γ ⊢[PRAAx] kernelWeight T N e zero ≐ eqb zero e := by
  ipra_cases eq_or_ne zero e as [eq,ne]
  · refine Prf.eqTrans ?_ (eqb_of_eq eq).eqSymm
    ipra_rw [eq.eqSymm] using [subst_kernelWeight]
    exact kernel_origin _ _
  exact (kernel_off (.impI (ne.wk.impE (word_empty Prf.hyp0).eqSymm))).eqTrans
    (eqb_of_ne ne).eqSymm

theorem outside_width (room : Γ ⊢[PRAAx] le t T) (hi : Γ ⊢[PRAAx] le (pw (succ T) N) e) :
    Γ ⊢[PRAAx] neg (word T N e t) :=
  .impI (le_lt_absurd _ hi.wk (word_bound _ _ _ _ Prf.hyp0 room.wk))

theorem kernel_tail (room : Γ ⊢[PRAAx] le t T) (hi : Γ ⊢[PRAAx] le (pw (succ T) N) e) :
    Γ ⊢[PRAAx] kernelWeight T N e t ≐ zero :=
  kernel_off (outside_width room hi)

theorem shifted_tail (hv : Γ ⊢[PRAAx] lt v N) (room : Γ ⊢[PRAAx] le (succ t) T)
    (hi : Γ ⊢[PRAAx] le (pw (succ T) N) e) :
    Γ ⊢[PRAAx] shiftedWeight T N e t v ≐ zero :=
  shifted_off hv room (outside_width room hi)

#print axioms word_empty
#print axioms kernel_origin
#print axioms kernel_initial
#print axioms outside_width
#print axioms kernel_tail
#print axioms shifted_tail

end LeanProofs.IPRA.Combinatorics.Multinomial
