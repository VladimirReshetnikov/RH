import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicRefinedCount
import IPRADerivations.Foundations.FilteredRepresentativeIndex

/-! # Indexing maximal classes by two short matrices

Assign one index to each distinct pair of short matrices among the retained
rows. The first occurrence provides a representative, even if the table
contains the same pair many times. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 25000

namespace LeanProofs.IPRA.Analysis.CyclotomicFrame

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Foundations.BoundedSyntax (onRows)
open LeanProofs.IPRA.Foundations.FilteredEnumeration
open LeanProofs.IPRA.QBody (agrees)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def maximalCount (G R : QBody) (mask : PTm 2) (N P U b x : PTm n) :=
  repCount mask (shortTag G R) N x (shortArgs x P U b)

def maximalIndex (G R : QBody) (mask : PTm 2) (N P U b x i : PTm n) :=
  repIndex mask (shortTag G R) N x (shortArgs x P U b) i

def maximalRow (G R : QBody) (mask : PTm 2) (N P U b x r : PTm n) :=
  repRow mask (shortTag G R) N x (shortArgs x P U b) r

ipra_subst maximalCount [subst_repCount,subst_shortArgs]
ipra_subst maximalIndex [subst_repIndex,subst_shortArgs]
ipra_subst maximalRow [subst_repRow,subst_shortArgs]

theorem maximal_count (G R : QBody) (mask : PTm 2) (N P U b x : PTm n) :
    Γ ⊢[PRAAx] le (maximalCount G R mask N P U b x) (pw (succ (b+b)) (num 4*phi P*(U*U))) :=
  representative_count mask _ N _ x _ (short_tag_bounded G R mask N P U b x)

theorem maximal_index_iff (G R : QBody) (mask : PTm 2) (N P U b x i j : PTm n)
    (s : Γ ⊢[PRAAx] shortPairs G R mask N P U b x)
    (hi : Γ ⊢[PRAAx] lt i N) (ai : Γ ⊢[PRAAx] neg (inst2 mask i x ≐ zero))
    (hj : Γ ⊢[PRAAx] lt j N) (aj : Γ ⊢[PRAAx] neg (inst2 mask j x ≐ zero)) :
    let idx := maximalIndex G R mask N P U b x
    Γ ⊢[PRAAx] Fm.iff (idx i ≐ idx j)
      (agrees G G (U*U) (phi P) (pairT i x) (pairT j x) ⋏
        agrees R R (U*U) (phi P) (pairT i x) (pairT j x)) := by
  refine (rep_index_iff mask (shortTag G R) N x (shortArgs x P U b) i j hi ai hj aj).iffTrans
    (short_tag_iff G R P U x b i j ?_ ?_)
  · ipra_elim s at i with [hi,ai] using [shortPairs,onRows,subst_shortPair,subst_inst2]
  · ipra_elim s at j with [hj,aj] using [shortPairs,onRows,subst_shortPair,subst_inst2]

theorem maximal_index (G R : QBody) (mask : PTm 2) (N P U b x i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i N) (ai : Γ ⊢[PRAAx] neg (inst2 mask i x ≐ zero)) :
    Γ ⊢[PRAAx] lt (maximalIndex G R mask N P U b x i) (maximalCount G R mask N P U b x) :=
  (rep_index mask (shortTag G R) N x (shortArgs x P U b) i hi ai).andE₁

theorem maximal_row (G R : QBody) (mask : PTm 2) (N P U b x r : PTm n)
    (hr : Γ ⊢[PRAAx] lt r (maximalCount G R mask N P U b x)) :
    let i := maximalRow G R mask N P U b x r
    Γ ⊢[PRAAx] lt i N ⋏ neg (inst2 mask i x ≐ zero) ⋏ maximalIndex G R mask N P U b x i ≐ r :=
  rep_row mask (shortTag G R) N x (shortArgs x P U b) r hr

#print axioms maximal_count
#print axioms maximal_index_iff
#print axioms maximal_index
#print axioms maximal_row

end LeanProofs.IPRA.Analysis.CyclotomicFrame
