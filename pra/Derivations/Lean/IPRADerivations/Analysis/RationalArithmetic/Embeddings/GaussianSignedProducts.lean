import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianSignedScalar
import IPRADerivations.DiophantineNumberTheory.Coprime

/-! # Equality and divisibility of products of signed Gaussian scalars -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.Analysis.GaussianSignedProducts

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionSignedScalar
  (signed signed_congr signed_mul code_numerator code_denominator recode_code)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_add' dvd_mul' dvd_sub')
open GaussianRationalHorner (qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open RationalGaussianEmbedding (rational_cross rational_equal_of_embed)
open RationalIntegerNormalization (integerCode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The numerator pair stored in a signed integer code. -/
theorem signed_parts (a b : PTm n) :
    Γ ⊢[PRAAx] fstT (fstT (signed a b)) ≐ pairT (monus a b) (monus b a) :=
  (congrFst ((fst_pair _ _).eqTrans (recode_code _))).eqTrans (fst_pair _ _)

/-- Two signed codes are equal only if the two differences agree. -/
theorem signed_balance {a b c d : PTm n} (h : Γ ⊢[PRAAx] signed a b ≐ signed c d) :
    Γ ⊢[PRAAx] a + d ≐ c + b := by
  let x : ZT n := ⟨a, b⟩
  let y : ZT n := ⟨c, d⟩
  have eq := rational_equal_of_embed (integerCode x) (integerCode y) h
  apply ZT.derive (u := x) (v := y)
  simpa [ZT.toZ_eq (code_numerator (Γ := Γ) x), ZT.toZ_eq (code_numerator (Γ := Γ) y),
    natEq (code_denominator (Γ := Γ) x), natEq (code_denominator (Γ := Γ) y)] using
    ZT.toZ_eq (rational_cross _ _ eq)

variable {K c e p a b : PTm n}

/-- If `(a − b)(c − e) = K` as signed codes, then `K + a e + b c = a c + b e`. -/
theorem scalar_balance (h : Γ ⊢[PRAAx] qmul (signed a b) (signed c e) ≐ signed K zero) :
    Γ ⊢[PRAAx] K + (a*e + b*c) ≐ a*c + b*e := by
  have E := h.eqSymm.eqTrans (signed_mul a b c e)
  exact (signed_balance E).eqTrans (add_zero _)

/-- A common divisor of both parts of the first factor divides the product. Since one of
`a ∸ b`, `b ∸ a` is zero, this says that the absolute value of `a − b` divides `K`. -/
theorem scalar_divisor (hp : Γ ⊢[PRAAx] p ≐ succ (pred p))
    (h : Γ ⊢[PRAAx] qmul (signed a b) (signed c e) ≐ signed K zero)
    (hu : Γ ⊢[PRAAx] dvd p (monus a b)) (hv : Γ ⊢[PRAAx] dvd p (monus b a)) :
    Γ ⊢[PRAAx] dvd p K := by
  have normalized : Γ ⊢[PRAAx] signed (monus a b) (monus b a) ≐ signed a b :=
    signed_congr ((monus_max a b).eqTrans (add_comm _ _))
  have bal := scalar_balance ((qmul_congr normalized (.eqRefl _)).eqTrans h)
  exact dvd_sub' hp
    (dvd_congr bal.eqSymm (dvd_add' hp (dvd_mul' hp c hu) (dvd_mul' hp e hv)))
    (dvd_add' hp (dvd_mul' hp e hu) (dvd_mul' hp c hv))

#print axioms signed_balance
#print axioms scalar_divisor

end LeanProofs.IPRA.Analysis.GaussianSignedProducts
