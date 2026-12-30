import IPRADerivations.Analysis.Polynomials.Coefficients.NamedCoefficients.GaussianNamedQuadraticPolynomial

/-! # Tables of signed quadratic polynomials with a common generator

Row j combines the two signed coefficient lists at that index. A
common bound on the second list lets all rows share one clock for
the generator. No size estimate on the first list is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.GaussianNamedQuadraticTable

open_ipra

open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianEuclideanDistanceName (pointCN subst_pointCN)
open GaussianGeneralCoefficientNames (generalCN subst_generalCN)
open GaussianNamedQuadraticPolynomial (data coefficients caps subst_caps)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def table (r x A B C D : PTm n) :=
  pairT (pairT r x) (pairT (pairT A B) (pairT C D))

def slot : PTm 2 :=
  let a := fstT (sndT (var 1))
  let c := sndT (sndT (var 1))
  pairT (fstT (var 1)) (pairT
    (pairT (entry (fstT a) (var 0)) (entry (sndT a) (var 0)))
    (pairT (entry (fstT c) (var 0)) (entry (sndT c) (var 0))))

def bounds (L m r C D : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift L) ⟶ caps (Syn.shift m) (Syn.shift r)
    (entry (Syn.shift C) (var 0)) (entry (Syn.shift D) (var 0)))

ipra_subst table
ipra_subst bounds [Syn.shift_subst,Syn.subst_shift,subst_caps,subst_entry]

theorem slot_at (j r x A B C D : PTm n) :
    Γ ⊢[PRAAx] inst2 slot j (table r x A B C D) ≐ data r x (entry A j) (entry B j) (entry C j) (entry D j) := by
  ipra_eval [slot,table,data,subst_entry]

theorem caps_at (L m r C D j : PTm n)
    (h : Γ ⊢[PRAAx] bounds L m r C D) (hj : Γ ⊢[PRAAx] lt j L) :
    Γ ⊢[PRAAx] caps m r (entry C j) (entry D j) := by
  ipra_elim h at j with [hj] using [bounds,subst_caps,subst_entry]

theorem bounds_at (L m r C D j i : PTm n)
    (h : Γ ⊢[PRAAx] bounds L m r C D) (hj : Γ ⊢[PRAAx] lt j L) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] le (Common.ad (entry (entry C j) i) (entry (entry D j) i)) r := by
  have row := caps_at L m r C D j h hj
  ipra_elim row at i with [hi] using [caps,Common.ad,subst_entry]

theorem regular (f : PR 2) (L d r x A B C D : PTm n)
    (hf : Γ ⊢[PRAAx] pointCN f x) (h : Γ ⊢[PRAAx] bounds L (succ d) r C D) :
    Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift L) ⟶ generalCN (coefficients f) (Syn.shift d)
      (inst2 slot (var 0) (Syn.shift (table r x A B C D)))) := by
  ipra_enter [hj] with [hf,h] using [subst_pointCN,subst_bounds,subst_table,subst_generalCN]
  ipra_rw [slot_at] using [subst_generalCN]
  exact GaussianNamedQuadraticPolynomial.regular f _ _ _ _ _ _ _ hf (caps_at _ _ _ _ _ _ h hj)

#print axioms slot_at
#print axioms caps_at
#print axioms bounds_at
#print axioms regular

end LeanProofs.IPRA.Analysis.GaussianNamedQuadraticTable
