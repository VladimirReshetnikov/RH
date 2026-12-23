import IPRADerivations.Algebra.FiniteFields.EvenScalarSquare
import IPRADerivations.Algebra.FiniteFields.ConjugateSquare
import IPRADerivations.Algebra.PolynomialWords.QuadraticIrreducible

/-! # The two conjugates of a rootless quadratic in even degree

The scalar (p−1)δ is nonzero and its square roots are nonscalar
when X² + δ has no root modulo p. Frobenius therefore negates
each root in any even-degree extension. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteFields

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Algebra.PolynomialWords (noRoot)
open WordField

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d H δ x : PTm n}

theorem inert_scalar_miss (hp : Γ ⊢[PRAAx] le one p) (miss : Γ ⊢[PRAAx] noRoot p δ)
    (hx : Γ ⊢[PRAAx] lt x p) :
    Γ ⊢[PRAAx] neg (rem (x*x) p ≐ rem (pred p * δ) p) := by
  have u := Common.pos_of_one_le hp
  have top : Γ ⊢[PRAAx] pred p * δ + δ ≐ p * δ + zero := by
    ipra_lc -𝔞(δ) * natEq u
  have r := (div_mod_unique_at u top hp).andE₂
  unfold noRoot at miss
  ipra_specialize miss at x as bad with [hx] using [neg,rem,pw]
  ipra_rw [Common.pw_two] at bad using [neg,rem]
  exact .impI (bad.wk.impE ((DiophantineNumberTheory.ModularCertificate.rem_add_congr u.wk Prf.hyp0 (.eqRefl (rem δ p))).eqTrans r.wk))

theorem inert_scalar_nonzero (hp : Γ ⊢[PRAAx] le one p) (miss : Γ ⊢[PRAAx] noRoot p δ) :
    Γ ⊢[PRAAx] neg (rem (pred p * δ) p ≐ zero) := by
  have bad := inert_scalar_miss hp miss (show Γ ⊢[PRAAx] lt zero p from hp)
  ipra_rw [zero_mul,rem_zero] at bad using [neg,rem]
  exact .impI (bad.wk.impE Prf.hyp0.eqSymm)

theorem inert_conjugate (h : Γ ⊢[PRAAx] valid p d H) (miss : Γ ⊢[PRAAx] noRoot p δ)
    (hx : Γ ⊢[PRAAx] lt x (pw p d)) (sq : Γ ⊢[PRAAx] mul p d H x x ≐ rem (pred p * δ) p) :
    Γ ⊢[PRAAx] plus p d x (power p d H x p) ≐ zero := by
  refine conjugate_of_scalar_square h hx ?_ (lt_congr sq.eqSymm (.eqRefl _) (rem_lt _ _ (pos h)))
  ipra_cases (lt_or_le x p) as [small,big] with [h,miss,sq]
  · exact .botE _ ((inert_scalar_miss (pos h) miss small).impE
      ((scalar_product h small small).eqSymm.eqTrans sq))
  · exact big

theorem inert_square_pair (h : Γ ⊢[PRAAx] valid p d H)
    (odd : Γ ⊢[PRAAx] rem p two ≐ one) (even : Γ ⊢[PRAAx] dvd two d)
    (miss : Γ ⊢[PRAAx] noRoot p δ) :
    let x := rem (pred p * δ) p
    let b := scalarRoot p d H x
    let t := scalarRootInv p d H x
    Γ ⊢[PRAAx] member p d b ⋏ member p d t ⋏ mul p d H b b ≐ x ⋏
      mul p d H b t ≐ one ⋏ plus p d b (power p d H b p) ≐ zero := by
  have u := scalar_square_pair h odd even (rem_lt _ _ (pos h)) (inert_scalar_nonzero (pos h) miss)
  have sq := u.andE₂.andE₂.andE₁
  exact .andI u.andE₁ (.andI u.andE₂.andE₁ (.andI sq (.andI u.andE₂.andE₂.andE₂
    (inert_conjugate h miss u.andE₁.andE₁ sq))))

#print axioms inert_scalar_miss
#print axioms inert_scalar_nonzero
#print axioms inert_conjugate
#print axioms inert_square_pair

end LeanProofs.IPRA.Algebra.FiniteFields
