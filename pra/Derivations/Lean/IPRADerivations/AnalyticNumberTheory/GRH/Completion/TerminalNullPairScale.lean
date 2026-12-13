import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPairSum

/-! The singleton side contributes a single field scalar. Multiplication by that scalar after any Frobenius iterate preserves zero and addition. -/

set_option autoImplicit false
set_option maxHeartbeats 1220000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthMonicResidueRepack (packResidueVector pack_residue_vector_lt)
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord subst_firstMonicIrreducibleWord)
open WordField (plus subst_plus conjugate subst_conjugate)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def scale (p D a r x : PTm n) := times p D a (twist p D x r)
ipra_subst scale [subst_times,subst_twist]

theorem times_congr (p D : PTm n) {a b x y : PTm n}
    (ha : Γ ⊢[PRAAx] a ≐ b) (hx : Γ ⊢[PRAAx] x ≐ y) :
    Γ ⊢[PRAAx] times p D a x ≐ times p D b y := by
  ipra_rw [ha,hx] using [subst_times]

theorem scale_congr (p D a r : PTm n) {x y : PTm n} (e : Γ ⊢[PRAAx] x ≐ y) :
    Γ ⊢[PRAAx] scale p D a r x ≐ scale p D a r y := by
  ipra_rw [e] using [subst_scale]

theorem scale_zero (p D a r : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] scale p D a r zero ≐ zero := by
  have ok := WordField.first_valid hp hD
  exact (times_congr p D (.eqRefl a) (frob_zero ok r)).eqTrans (WordField.right_zero ok _)

theorem scale_add (p D a r x y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hD : Γ ⊢[PRAAx] le one D)
    (hx : Γ ⊢[PRAAx] lt x (pw p D)) (hy : Γ ⊢[PRAAx] lt y (pw p D)) :
    Γ ⊢[PRAAx] scale p D a r (plus p D x y) ≐ plus p D (scale p D a r x) (scale p D a r y) := by
  have ok := WordField.first_valid hp hD
  exact (times_congr p D (.eqRefl a) (frob_add ok hx hy r)).eqTrans (WordField.distribute ok _ _ _)

theorem singleton (p D S g U h m i k : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hD : Γ ⊢[PRAAx] le one D)
    (hi : Γ ⊢[PRAAx] lt i h) (hk : Γ ⊢[PRAAx] lt k m) (hh : Γ ⊢[PRAAx] h ≐ one) :
    Γ ⊢[PRAAx] fieldCell p D (matrix p D S g U h h m) i k ≐
      times p D (fieldCell p D g i zero) (fieldCell p D U zero k) := by
  have ok := WordField.first_valid hp hD
  refine (field_matrix p D S g U h h m i k hp hi hk).eqTrans ?_
  ipra_rw [hh] using [subst_fieldDot]
  refine (field_dot_next p D S g U zero i k hp hD).eqTrans ?_
  exact (WordField.congr_plus p D (field_dot_zero p D S g U i k hp) (.eqRefl _)).eqTrans
    (WordField.zero_plus ok (WordField.bound ok _ _))

#print axioms times_congr
#print axioms scale_congr
#print axioms scale_zero
#print axioms scale_add
#print axioms singleton

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
