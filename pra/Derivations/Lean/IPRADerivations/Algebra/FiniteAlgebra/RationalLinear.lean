import IPRADerivations.Core.EvalTactics
import IPRADerivations.Algebra.FiniteAlgebra.ClearedCoordinates
import IPRADerivations.Algebra.FiniteAlgebra.ResidueAdd
import IPRADerivations.Algebra.FiniteAlgebra.ResidueZeroFold
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.VectorScaling
import IPRADerivations.Foundations.PowerDigit
import IPRADerivations.Analysis.LinearAlgebra.Determinants.CauchyBinet.RowMultiplicity

/-! # Rational basis vectors and linear operations at fixed precision

Use a delta vector for each basis element. Its rational coordinates are
independent of the radix used to pack the modular basis. Sum vectors
with a common clearing factor, and multiply the factors for scaling. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (scalarVector subst_scalarVector scalar_vector_at)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueAdd (sumVector subst_sumVector sum_vector_at)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueZeroFold (packed_zero_coordinates)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJetResidueProducts (zero_coordinates_at)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowMultiplicity (digitRows subst_digitRows digit_rows_at)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence sequence_decode subst_sequence)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (power_digit)
open LeanProofs.IPRA.Analysis
open RationalPrimeDivisibility
open RationalArithmetic (multiply subst_multiply add subst_add)
open RationalAlgebra (multiply_congr multiply_add)
open GaussianRationalSyntheticBounds (natCode subst_natCode natCode_add natCode_multiply natCode_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rationalBasis (m i : PTm n) :=
  sequence (natCode (eqb (var 0) (var 1))) m i
ipra_subst rationalBasis [subst_sequence]

theorem rational_basis_at (m i l : PTm n) (hl : Γ ⊢[PRAAx] lt l m) :
    Γ ⊢[PRAAx] entry (rationalBasis m i) l ≐ natCode (eqb l i) := by
  refine (sequence_decode _ hl).eqTrans ?_
  ipra_eval [subst_natCode,subst_eqb]

theorem cleared_basis (p k q m i : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two q) :
    Γ ⊢[PRAAx] clearedTable p k one m (rationalBasis m i) (digitRows q m (pw q i)) := by
  unfold clearedTable
  ipra_enter [hl] with [hp,hq] using [subst_prime,subst_rationalBasis,subst_digitRows]
  ipra_scope l sh Δ shifting [q,m,i]
  have e := (digit_rows_at q' (pw q' i') hl).eqTrans (power_digit q' i' l hq)
  have r := (multiply_congr (.eqRefl (natCode one)) (rational_basis_at m' i' l hl)).eqTrans
    ((natCode_multiply _ _).eqTrans (natCode_congr ((one_mul _).eqTrans e.eqSymm)))
  exact agree_congr r.eqSymm (.eqRefl _) (agree_self _ _ _ hp)

private def addBody : PTm 2 :=
  add (entry (fstT (var 1)) (var 0)) (entry (sndT (var 1)) (var 0))

def rationalAdd (m X Y : PTm n) := sequence addBody m (pairT X Y)
ipra_subst rationalAdd [subst_sequence]

theorem rational_add_at (m X Y l : PTm n) (hl : Γ ⊢[PRAAx] lt l m) :
    Γ ⊢[PRAAx] entry (rationalAdd m X Y) l ≐ add (entry X l) (entry Y l) := by
  refine (sequence_decode addBody hl).eqTrans ?_
  ipra_eval [addBody,subst_add,subst_entry]

private def scaleBody : PTm 2 :=
  multiply (fstT (var 1)) (entry (sndT (var 1)) (var 0))

def rationalScale (m x Y : PTm n) := sequence scaleBody m (pairT x Y)
ipra_subst rationalScale [subst_sequence]

theorem rational_scale_at (m x Y l : PTm n) (hl : Γ ⊢[PRAAx] lt l m) :
    Γ ⊢[PRAAx] entry (rationalScale m x Y) l ≐ multiply x (entry Y l) := by
  refine (sequence_decode scaleBody hl).eqTrans ?_
  ipra_eval [scaleBody,subst_multiply,subst_entry]

theorem cleared_add_at {p k c m X Y A B l : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hl : Γ ⊢[PRAAx] lt l m)
    (hx : Γ ⊢[PRAAx] agreesAt p k (multiply (natCode c) (entry X l)) (natCode (entry A l)))
    (hy : Γ ⊢[PRAAx] agreesAt p k (multiply (natCode c) (entry Y l)) (natCode (entry B l))) :
    Γ ⊢[PRAAx] agreesAt p k (multiply (natCode c) (entry (rationalAdd m X Y) l))
      (natCode (entry (sumVector (pw p k) m A B) l)) := by
  have h := agree_add hp hx hy
  refine agree_congr (multiply_congr (.eqRefl _) (rational_add_at m X Y l hl).eqSymm)
    (natCode_congr (sum_vector_at (pw p k) m A B l hl).eqSymm) ?_
  exact agree_chain hp (agree_congr (multiply_add _ _ _).eqSymm (natCode_add _ _) h)
    (reverse_agreement hp (agree_remainder _ _ _ hp))

theorem cleared_add (p k c m X Y A B : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] clearedTable p k c m X A) (hy : Γ ⊢[PRAAx] clearedTable p k c m Y B) :
    Γ ⊢[PRAAx] clearedTable p k c m (rationalAdd m X Y) (sumVector (pw p k) m A B) := by
  unfold clearedTable
  ipra_enter [hl] with [hp] using [subst_prime,subst_rationalAdd,subst_sumVector]
  exact cleared_add_at hp hl (hx.allOpen.wk.impE hl) (hy.allOpen.wk.impE hl)

theorem cleared_scale (p k c d m x Y a B : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] agreesAt p k (multiply (natCode c) x) (natCode a))
    (hy : Γ ⊢[PRAAx] clearedTable p k d m Y B) :
    Γ ⊢[PRAAx] clearedTable p k (c*d) m (rationalScale m x Y) (scalarVector (pw p k) m a B) := by
  unfold clearedTable
  ipra_enter [hl] with [hp,hx] using [subst_prime,subst_agreesAt,subst_multiply,subst_natCode,
    subst_rationalScale,subst_scalarVector]
  ipra_scope l sh Δ shifting [p,k,m,x,Y,a,B]
  have h := cleared_pair hp hx (hy.allOpen.wk.impE hl)
  refine agree_congr (multiply_congr (.eqRefl _) (rational_scale_at m' x' Y' l hl).eqSymm)
    (natCode_congr (scalar_vector_at (pw p' k') m' a' B' l hl).eqSymm) ?_
  exact agree_chain hp h (reverse_agreement hp (agree_remainder _ _ _ hp))

theorem cleared_natural_scale (p k d m a Y B : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hy : Γ ⊢[PRAAx] clearedTable p k d m Y B) :
    Γ ⊢[PRAAx] clearedTable p k d m (rationalScale m (natCode a) Y) (scalarVector (pw p k) m a B) := by
  have e := (natCode_multiply (Γ := Γ) one a).eqTrans (natCode_congr (one_mul a))
  have h := cleared_scale p k one d m (natCode a) Y a B hp
    (agree_congr e.eqSymm (.eqRefl _) (agree_self _ _ _ hp)) hy
  ipra_rw [one_mul] at h using [subst_clearedTable]
  exact h

def rationalZero (m : PTm n) := sequence (natCode zero) m zero
ipra_subst rationalZero [subst_sequence]

theorem rational_zero_at (m l : PTm n) (hl : Γ ⊢[PRAAx] lt l m) :
    Γ ⊢[PRAAx] entry (rationalZero m) l ≐ natCode zero := by
  refine (sequence_decode _ hl).eqTrans ?_
  ipra_eval [subst_natCode]

theorem cleared_zero (p k c q m : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] clearedTable p k c m (rationalZero m) (digitRows q m zero) := by
  unfold clearedTable
  ipra_enter [hl] with [hp] using [subst_prime,subst_rationalZero,subst_digitRows]
  ipra_scope l sh Δ shifting [q,m,c]
  have e := zero_coordinates_at _ _ _ (packed_zero_coordinates q' m') hl
  have r := (multiply_congr (.eqRefl (natCode c')) (rational_zero_at m' l hl)).eqTrans
    ((natCode_multiply _ _).eqTrans (natCode_congr ((mul_zero _).eqTrans e.eqSymm)))
  exact agree_congr r.eqSymm (.eqRefl _) (agree_self _ _ _ hp)

#print axioms cleared_zero
#print axioms cleared_natural_scale
#print axioms cleared_basis
#print axioms cleared_add_at
#print axioms cleared_add
#print axioms cleared_scale

end LeanProofs.IPRA.Algebra.FiniteAlgebra
