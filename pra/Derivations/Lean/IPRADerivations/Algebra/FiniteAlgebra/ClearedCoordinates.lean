import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ResidueProducts
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ScaledNaturalSums
import IPRADerivations.Foundations.MasterCertificate

/-! # Rational coordinates with a common clearing factor

At precision p^k, A represents cY. Two tables can use different
clearing factors. For the product use their product, even when
neither factor is a unit at p. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6800

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Analysis
open RationalPrimeDivisibility
open RationalArithmetic (multiply subst_multiply multiply_guard)
open RationalAlgebra (multiply_associative multiply_congr)
open GaussianRationalSyntheticBounds (natCode subst_natCode natCode_multiply)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def clearedTable (p k c m Y A : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    agreesAt (Syn.shift p) (Syn.shift k)
      (multiply (natCode (Syn.shift c)) (entry (Syn.shift Y) (var 0)))
      (natCode (entry (Syn.shift A) (var 0))))
ipra_subst clearedTable [subst_agreesAt,subst_multiply,subst_natCode,subst_entry,Syn.subst_shift,Syn.shift_subst]

theorem cleared_table_at (p k c m Y A j : PTm n)
    (h : Γ ⊢[PRAAx] clearedTable p k c m Y A) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] agreesAt p k (multiply (natCode c) (entry Y j)) (natCode (entry A j)) := by
  ipra_elim h at j with [hj] using [clearedTable,subst_agreesAt,subst_multiply,subst_natCode,subst_entry]

theorem cleared_pair {p k c d x y a b : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] agreesAt p k (multiply (natCode c) x) (natCode a))
    (hy : Γ ⊢[PRAAx] agreesAt p k (multiply (natCode d) y) (natCode b)) :
    Γ ⊢[PRAAx] agreesAt p k (multiply (natCode (c*d)) (multiply x y)) (natCode (a*b)) := by
  have ix := integral_of_scalar_agreement hp (multiply_guard _ _) (nat_integral _ _ hp) hx
  exact agree_congr ((RationalNaturalProducts.multiply_shuffle _ _ _ _).eqTrans
    (multiply_congr (natCode_multiply _ _) (.eqRefl _))) (.eqRefl _) (product_agreement hp ix hx hy)

theorem cleared_term {p k c d m X Y A B i j : PTm n} (t : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] clearedTable p k c m X A) (hy : Γ ⊢[PRAAx] clearedTable p k d m Y B)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] agreesAt p k
      (multiply (natCode (c*d)) (multiply (multiply (entry X i) (entry Y j)) (natCode t)))
      (natCode (entry A i * entry B j * t)) := by
  have h := cleared_pair hp (cleared_table_at _ _ _ _ _ _ _ hx hi) (cleared_table_at _ _ _ _ _ _ _ hy hj)
  exact agree_congr (multiply_associative _ _ _) (.eqRefl _) (multiply_natural t hp h)

#print axioms cleared_table_at
#print axioms cleared_pair
#print axioms cleared_term

end LeanProofs.IPRA.Algebra.FiniteAlgebra
