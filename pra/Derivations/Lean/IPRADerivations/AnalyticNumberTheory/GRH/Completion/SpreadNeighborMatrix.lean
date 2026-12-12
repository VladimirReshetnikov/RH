import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborReverse

/-! Change of coordinates for one split neighbor. The matrix A
has its columns in Rv. For a neighbor this is the matrix of the
inclusion pL' → L on the first side in chosen bases. Write r for
the jth row, where j is the generating coordinate of v. All rows
are explicit multiples of r, and all columns are multiples of
the same quotient vector. These statements are modulo p². -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborMatrix

open_ipra
open SpreadNeighborGenerator (position quotient factors payload subst_position subst_payload
  inside generated factors_at)
open SpreadNeighborNormalize (two_square)
open SpreadNeighborPlaces (multiple subst_multiple)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def transpose (A : PTm 2) : PTm 2 :=
  inst2 A (fstT (var 1)) (pairT (var 0) (sndT (var 1)))

def columns (A v b : PTm 2) (p i x z : PTm n) :=
  Fm.all (lt (var 0) (succ (Syn.shift i)) ⟶
    multiple v A (Syn.shift p) (Syn.shift i) (Syn.shift x) (pairT (var 0) (Syn.shift z))
      (inst2 b (var 0) (Syn.shift z)))

def pivotRow (v : PTm 2) (p i x z : PTm n) := pairT (position v p i x) z

ipra_subst columns [Syn.subst_shift,Syn.shift_subst,subst_multiple]
ipra_subst pivotRow [subst_position]

theorem transpose_at (A : PTm 2) (k t z : PTm n) :
    Γ ⊢[PRAAx] inst2 (transpose A) k (pairT t z) ≐ inst2 A t (pairT k z) := by
  ipra_eval [transpose]
  exact congrInst2 A (fst_pair t z) (congrPairT (.eqRefl k) (snd_pair t z))

theorem column (A v b : PTm 2) (p i x z k : PTm n) (h : Γ ⊢[PRAAx] columns A v b p i x z)
    (hk : Γ ⊢[PRAAx] lt k (succ i)) :
    Γ ⊢[PRAAx] multiple v A p i x (pairT k z) (inst2 b k z) := by
  ipra_elim h at k with [hk] using [columns,subst_multiple]

theorem cell (A v b : PTm 2) (p i x z t k : PTm n) (h : Γ ⊢[PRAAx] columns A v b p i x z)
    (ht : Γ ⊢[PRAAx] lt t (succ i)) (hk : Γ ⊢[PRAAx] lt k (succ i)) :
    Γ ⊢[PRAAx] rem (inst2 A t (pairT k z)) (p*p) ≐ rem (inst2 b k z*inst2 v t x) (p*p) := by
  have c := column _ _ _ _ _ _ _ _ h hk
  ipra_elim c at t with [ht] using [multiple]

theorem factor (A v b : PTm 2) (p i x z t k : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (h : Γ ⊢[PRAAx] columns A v b p i x z)
    (ht : Γ ⊢[PRAAx] lt t (succ i)) (hk : Γ ⊢[PRAAx] lt k (succ i)) :
    Γ ⊢[PRAAx] rem (inst2 A t (pairT k z)) (p*p) ≐
      rem (inst2 (transpose A) k (pivotRow v p i x z)*quotient v p i x t) (p*p) := by
  have pos := Common.pos_of_two_le (two_square hp.andE₁)
  have e := cell _ _ _ _ _ _ _ _ _ h (inside v p i x) hk
  unfold pivotRow
  ipra_rw [transpose_at]
  refine (cell _ _ _ _ _ _ _ _ _ h ht hk).eqTrans ?_
  refine (rem_mul_congr pos (.eqRefl _) (generated v _ _ _ _ hp ht)).eqTrans ?_
  exact (congrAp2 remF (mul_assoc _ _ _).eqSymm (.eqRefl _)).eqTrans
    (rem_mul_congr pos e.eqSymm (.eqRefl _))

theorem rows (A v b : PTm 2) (p i x z t : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (h : Γ ⊢[PRAAx] columns A v b p i x z) (ht : Γ ⊢[PRAAx] lt t (succ i)) :
    Γ ⊢[PRAAx] multiple (transpose A) (transpose A) p i (pivotRow v p i x z)
      (pairT t z) (quotient v p i x t) := by
  ipra_enter [hk] with [hp,h,ht] using [Fermat.subst_prime,subst_columns,subst_pivotRow,
    SpreadNeighborGenerator.subst_quotient]
  ipra_rw [transpose_at]
  exact (factor _ _ _ _ _ _ _ _ _ hp h ht hk).eqTrans
    (congrAp2 remF (mul_comm _ _) (.eqRefl _))

theorem cols (A v b : PTm 2) (p i x z k : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (h : Γ ⊢[PRAAx] columns A v b p i x z) (hk : Γ ⊢[PRAAx] lt k (succ i)) :
    Γ ⊢[PRAAx] multiple (factors v) A p i (payload p i x) (pairT k z)
      (inst2 (transpose A) k (pivotRow v p i x z)) := by
  ipra_enter [ht] with [hp,h,hk] using [Fermat.subst_prime,subst_columns,subst_pivotRow,subst_payload]
  exact (factor A v b _ _ _ _ _ _ hp h ht hk).eqTrans
    (congrAp2 remF (congrMul (.eqRefl _) (factors_at v _ _ _ _).eqSymm) (.eqRefl _))

#print axioms rows
#print axioms cols

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborMatrix
