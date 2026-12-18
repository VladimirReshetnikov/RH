import IPRADerivations.Analysis.Polynomials.Valuations.CyclotomicMultivariate.Points

/-!
# One variable changes when a root is appended

Only the first t entries of the root history affect the point
after t substitutions. The next substitution changes precisely
the coordinate numbered s−t−1.
-/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicMultivariate

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open CyclotomicPowers (argument subst_argument)
open RationalMatrixHorner.Multivariate (outside)

variable {n : ℕ} {Γ : List (Fm PTm n)} {R S t i s : PTm n}

def extendsThrough (R S t : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift t) ⟶
    entry (Syn.shift R) (succ (var 0)) ≐ entry (Syn.shift S) (succ (var 0)))
ipra_subst extendsThrough [subst_entry,Syn.subst_shift,Syn.shift_subst]

theorem extends_at (p U m H : PTm n) (a : Γ ⊢[PRAAx] extendsThrough R S t)
    (hi : Γ ⊢[PRAAx] lt i t) :
    Γ ⊢[PRAAx] chosen p U m H R i ≐ chosen p U m H S i := by
  ipra_specialize a at i as e with [hi] using [extendsThrough,subst_entry]
  dsimp only [chosen]
  ipra_rw [e] using [CyclotomicAverage.subst_root]

theorem current_old (p U m H X R j : PTm n) (ht : Γ ⊢[PRAAx] lt t s) :
    Γ ⊢[PRAAx] entry (points p U m H X s R j t) (coordinate s t) ≐ entry X (coordinate s t) :=
  point_old _ _ _ _ _ _ _ (coordinate_lt ht)
    (le_congr (.eqRefl _) (coordinate_twice ht).eqSymm (le_refl _))

theorem current_new (p U m H X R j : PTm n) (ht : Γ ⊢[PRAAx] lt t s) :
    Γ ⊢[PRAAx] entry (points p U m H X s R j (succ t)) (coordinate s t) ≐
      argument (chosen p U m H R t) m j := by
  have a := lt_congr (coordinate_twice ht).eqSymm (.eqRefl _) (le_refl (succ t))
  refine (point_new _ _ _ _ _ _ _ (coordinate_lt ht) a).eqTrans ?_
  ipra_rw [coordinate_twice ht] using [subst_argument,subst_chosen]

private theorem off_at (p U m H X j : PTm n) (a : Γ ⊢[PRAAx] extendsThrough R S t)
    (hi : Γ ⊢[PRAAx] lt i s) (ne : Γ ⊢[PRAAx] neg (i ≐ coordinate s t)) :
    Γ ⊢[PRAAx] entry (points p U m H X s R j t) i ≐
      entry (points p U m H X s S j (succ t)) i := by
  ipra_cases lt_or_le (coordinate s i) t as [early,late] with [hi,a,ne]
  · have b := lt_of_lt_of_le early (le_of_lt (le_refl (succ t)))
    refine (point_new _ _ _ _ _ _ _ hi early).eqTrans (Prf.eqTrans ?_ (point_new _ _ _ _ _ _ _ hi b).eqSymm)
    ipra_rw [extends_at p U m H a early] using [subst_argument]
  ipra_cases lt_or_eq_of_le late as [after,hit] with [hi,ne,late]
  · exact (point_old _ _ _ _ _ _ _ hi late).eqTrans (point_old _ _ _ _ _ _ _ hi after).eqSymm
  · refine (ne.impE ?_).botE _
    ipra_rw [hit] using [subst_coordinate]
    exact (coordinate_twice hi).eqSymm

theorem off_coordinate (p U m H X j s : PTm n) (a : Γ ⊢[PRAAx] extendsThrough R S t) :
    Γ ⊢[PRAAx] outside (points p U m H X s R j t) (points p U m H X s S j (succ t))
      s (coordinate s t) := by
  unfold outside
  ipra_enter [hi,ne] with [a] using [subst_extendsThrough,subst_points,subst_coordinate,subst_entry,neg]
  exact off_at _ _ _ _ _ _ a hi ne

#print axioms extends_at
#print axioms current_old
#print axioms current_new
#print axioms off_coordinate

end LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicMultivariate
