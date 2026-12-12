import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborMatrixCheck
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborProductCode
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborFiniteGroup

/-! A single computed test of integral isometry between two
classes. Requiring X = X(YX) rejects noncanonical encodings of
the forward map. Only existence of an inverse is used below, so
its encoding need not be unique. -/

set_option autoImplicit false
set_option maxHeartbeats 330000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborIsometryCheck

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open SpreadNeighborMatrixCheck
open SpreadNeighborLattice (isometry preserves subst_preserves)
open SpreadNeighborTraceForm (pull subst_pull)
open SpreadNeighborShellCheck (miss subst_miss matched)
open SpreadNeighborInverseBound (normalize subst_normalize)
open SpreadMatrixTrace (same subst_same)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def expense (T : PTm 2) (N t u X j : PTm n) :=
  cost SpreadNeighborMatrixCheck.compare N
    (pairT (pull (inst2 T j (pairT zero u)) X N) (inst2 T j (pairT zero t)))

def body (T : PTm 2) : PTm 2 :=
  expense T (fstT (var 1)) (fstT (sndT (var 1))) (fstT (sndT (sndT (var 1))))
    (sndT (sndT (sndT (var 1)))) (var 0)

def forms (T : PTm 2) (M N t u X : PTm n) :=
  ap2 (sumF (body T)) M (pairT N (pairT t (pairT u X)))

def check (T : PTm 2) (M N t u X Y : PTm n) :=
  miss (normalize Y X N) X +
    ((cost ints N X + cost ints N Y) +
      ((cost unit N (rightMap Y X N N N) + cost unit N (rightMap X Y N N N)) +
        forms T M N t u X))

ipra_subst expense [subst_cost,subst_pull]
ipra_subst forms
ipra_subst check [subst_miss,subst_normalize,subst_cost,subst_rightMap,subst_forms]

variable {T : PTm 2} {M N t u X Y : PTm n}

theorem body_at (T : PTm 2) (N t u X j : PTm n) :
    Γ ⊢[PRAAx] inst2 (body T) j (pairT N (pairT t (pairT u X))) ≐ expense T N t u X j := by
  ipra_eval [body,subst_expense]

theorem agree (h : Γ ⊢[PRAAx] forms T M N t u X ≐ zero) :
    Γ ⊢[PRAAx] preserves T M N (pairT zero t) (pairT zero u) X := by
  ipra_enter [hj] with [h] using [subst_forms,subst_same,subst_pull]
  exact same_of_zero ((body_at _ _ _ _ _ _).eqSymm.eqTrans (sum_zero_elim _ h hj))

theorem of_match (h : Γ ⊢[PRAAx] preserves T M N (pairT zero t) (pairT zero u) X) :
    Γ ⊢[PRAAx] forms T M N t u X ≐ zero := by
  apply sum_zero_of_bounded
  ipra_enter [hj] with [h] using [subst_preserves]
  refine (body_at _ _ _ _ _ _).eqTrans (zero_of_same ?_)
  ipra_elim h at (var 0) with [hj] using [subst_same,subst_pull]

theorem passing (h : Γ ⊢[PRAAx] check T M N t u X Y ≐ zero) :
    Γ ⊢[PRAAx] (normalize Y X N ≐ X) ⋏ isometry T M N t u X Y := by
  have a := Common.add_eq_zero_right h
  have b := Common.add_eq_zero_left a
  have c := Common.add_eq_zero_right a
  have d := Common.add_eq_zero_left c
  exact .andI (Common.eq_of_eqb_compl_zero (Common.add_eq_zero_left h))
    (.andI (integer_of_zero (Common.add_eq_zero_left b))
      (.andI (integer_of_zero (Common.add_eq_zero_right b))
        (.andI (.andI (identity_of_zero (Common.add_eq_zero_left d))
          (identity_of_zero (Common.add_eq_zero_right d))) (agree (Common.add_eq_zero_right c)))))

theorem both {a b : PTm n} (x : Γ ⊢[PRAAx] a ≐ zero) (y : Γ ⊢[PRAAx] b ≐ zero) :
    Γ ⊢[PRAAx] a+b ≐ zero := (congrAdd x y).eqTrans (zero_add _)

theorem of_product {G K : PTm n}
    (h : Γ ⊢[PRAAx] isometry T M N t u (rightMap G K N N N) Y) :
    Γ ⊢[PRAAx] check T M N t u (rightMap G K N N N) Y ≐ zero := by
  ipra_obtain ⟨a,b,c,d⟩ := h
  exact both (matched (SpreadNeighborProductCode.fixed c))
    (both (both (zero_of_integer a) (zero_of_integer b))
      (both (both (zero_of_identity c.andE₁) (zero_of_identity c.andE₂)) (of_match d)))

#print axioms passing
#print axioms of_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborIsometryCheck
