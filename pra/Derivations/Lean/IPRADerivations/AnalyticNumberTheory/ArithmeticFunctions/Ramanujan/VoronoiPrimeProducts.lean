import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiPrimeMask
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.SelectedResidueLabels

/-! # A Jacobi row certified by one product of labels

The mask chooses which residue classes contribute to the product.
Its factors are natural label codes. A separate array records the
natural representative of the signed coefficient at each chosen
index. The hypotheses on the label map are independent of the row. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Voronoi

open_ipra
open LeanProofs.IPRA.IntOrder (zabs)
open LeanProofs.IPRA.Foundations.SumLabelFold
open ModularArithmetic (selected subst_selected read_selected multiple_of_product products)
open Primes (prime)

structure ProductLabels where
  value : PTm 2
  combine : PTm 3
  residues : PTm 2
  factors : PTm 2

namespace ProductLabels

variable {n : ℕ} {Γ : List (Fm PTm n)} (A : ProductLabels)
variable {q h M j t v w b p k y : PTm n}

def entries (x : ZB) (q h M m j t v w b : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶
    selected A.value (Syn.shift m) (Syn.shift w)
      (primeMask (Syn.shift q) (Syn.shift h) (Syn.shift M) (Syn.shift j) (Syn.shift t) (var 0))
      (x.val (var 0) (Syn.shift v)) (inst2 A.residues (var 0) (Syn.shift b))
      (inst2 A.factors (var 0) (Syn.shift b)))
ipra_subst entries [subst_selected,subst_primeMask,ZB.subst_val,subst_inst2]

def certificate (x : ZB) (q h M m j t v w b : PTm n) :=
  A.entries x q h M m j t v w b ⋏
    (fold A.value A.combine A.factors M b w ≐ inst2 A.value zero w)
ipra_subst certificate [subst_entries,subst_fold,subst_inst2]

def calibration (m y w : PTm n) :=
  preservesAdd A.value A.combine w ⋏ (inst2 A.value m w ≐ inst2 A.value zero w) ⋏
    neg (inst2 A.value y w ≐ inst2 A.value zero w)
ipra_subst calibration [subst_preservesAdd,subst_inst2]

theorem row_multiple (x : ZB) (hp : Γ ⊢[PRAAx] prime p) (hy : Γ ⊢[PRAAx] dvd (pw p k) y)
    (cal : Γ ⊢[PRAAx] A.calibration (pw p (succ k)) y w)
    (row : Γ ⊢[PRAAx] A.certificate x q h M (pw p (succ k)) j t v w b) :
    Γ ⊢[PRAAx] dvd (pw p (succ k)) (zabs (primeSum x q h t M j v)) := by
  refine multiple_of_product A.value A.combine (primeTerms x) A.residues A.factors M
    (termData q h M j t v) b b hp hy cal.andE₂.andE₂ cal.andE₁ cal.andE₂.andE₁ ?_ row.andE₂
  have es := row.andE₁.allOpen
  simp only [Syn.shift,pw,subst_ap2,ConciseIPRA.PTm.subst_succ] at es
  unfold products
  ipra_enter [hu] with [cal] using [subst_calibration,subst_termData]
  exact read_selected A.value A.combine cal.andE₁ cal.andE₂.andE₁
    (mask_bit _ _ _ _ _ _) (prime_term x _ _ _ _ _ _ _) (es.wk.impE hu)

#print axioms subst_entries
#print axioms subst_certificate
#print axioms subst_calibration
#print axioms row_multiple

end ProductLabels

end LeanProofs.IPRA.AnalyticNumberTheory.Voronoi
