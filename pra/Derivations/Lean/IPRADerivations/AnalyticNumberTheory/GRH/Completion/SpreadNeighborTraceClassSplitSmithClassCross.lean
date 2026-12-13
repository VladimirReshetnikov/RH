import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithClassMatch

/-! The weighted incidence matrix of the two lists. A nonempty
cell has either normalization by the two automorphism orders.
Reversing the direction of the matching transposes this matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q i j : PTm n}

def price (s e p q i : PTm n) := inst2 weights i (data s e p) * common s e q

def cross (s e p q i j : PTm n) := eqb (mate s e p q i) j * price s e p q i

def crossTable : PTm 3 :=
  let a := fstT (var 2)
  let b := sndT (var 2)
  cross (fstT a) (sndT a) (fstT b) (sndT b) (var 0) (var 1)

ipra_subst price [subst_inst2,subst_data,subst_common]
ipra_subst cross [subst_eqb,subst_mate,subst_price]

theorem cross_at (s e p q i j : PTm n) :
    Γ ⊢[PRAAx] inst3 crossTable i j (matchData s e p q) ≐ cross s e p q i j := by
  ipra_eval [inst3,crossTable,matchData,subst_cross]

theorem row_at (s e p q i j : PTm n) :
    Γ ⊢[PRAAx] inst2 (rowB crossTable) j (pairT i (matchData s e p q)) ≐ cross s e p q i j := by
  rw [inst2_rowB]
  ipra_rw [fst_pair,snd_pair] using [subst_inst3]
  exact cross_at _ _ _ _ _ _

theorem col_at (s e p q i j : PTm n) :
    Γ ⊢[PRAAx] inst2 (colB crossTable) i (pairT j (matchData s e p q)) ≐ cross s e p q i j := by
  rw [inst2_colB]
  ipra_rw [fst_pair,snd_pair] using [subst_inst3]
  exact cross_at _ _ _ _ _ _

variable (s e : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] prime q)
  (hi : Γ ⊢[PRAAx] lt i (classCount s e p)) (hj : Γ ⊢[PRAAx] lt j (classCount s e q))
include hp hq hi hj

theorem mate_reverse (d : Γ ⊢[PRAAx] mate s e p q i ≐ j) : Γ ⊢[PRAAx] mate s e q p j ≐ i := by
  have a := mate_cancel s e hp hq hi (lt_congr d.eqSymm (.eqRefl _) hj)
  ipra_rw [d] at a using [subst_mate]
  exact a

theorem cross_swap : Γ ⊢[PRAAx] cross s e p q i j ≐ cross s e q p j i := by
  unfold cross
  ipra_cases (eq_or_ne (mate s e p q i) j) as [d,h] with [hp,hq,hi,hj]
  · have b := mate_reverse s e hp hq hi hj d
    have a := mate_weight s e hp hq hi (lt_congr d.eqSymm (.eqRefl _) hj)
    ipra_rw [d] at a using [subst_inst2]
    ipra_rw [eqb_of_eq d,eqb_of_eq b,one_mul,one_mul]
    exact a
  · ipra_cases (eq_or_ne (mate s e q p j) i) as [d,g] with [hp,hq,hi,hj,h]
    · exact .botE _ (h.impE (mate_reverse s e hq hp hj hi d))
    · ipra_rw [eqb_of_ne h,eqb_of_ne g,zero_mul,zero_mul]

#print axioms cross_at
#print axioms row_at
#print axioms col_at
#print axioms mate_reverse
#print axioms cross_swap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
