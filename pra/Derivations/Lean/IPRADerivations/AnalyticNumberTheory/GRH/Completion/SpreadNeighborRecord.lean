import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborRebase

/-! Pack the actual pivot rows for a family of split places.
The data at place l are paired as (l,x) and used both by the
original generator and by the change of coordinates matrix.
Equality of records gives a single scalar over each place
carrying one new pivot row to the other. -/

set_option autoImplicit false
set_option maxHeartbeats 420000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRecord

open_ipra
open SpreadNeighborMatrix (transpose pivotRow subst_pivotRow)
open SpreadNeighborPlaces (label multiple subst_label)
open SpreadNeighborScale (scale subst_scale)
open SpreadMassNeighbors (degree)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def data (p i x : PTm n) := pairT p (pairT i x)

def address (v : PTm 2) (p i l x : PTm n) := pivotRow v p i (pairT l x) (pairT l x)

def lookup (T v : PTm 2) : PTm 2 :=
  inst2 T (var 0) (address v (fstT (sndT (var 1))) (fstT (sndT (sndT (var 1))))
    (fstT (var 1)) (sndT (sndT (sndT (var 1)))))

def record (A v : PTm 2) (p i f x : PTm n) := label (lookup (transpose A) v) p i f (data p i x)

def ratio (A v B w : PTm 2) (p i l x y : PTm n) :=
  scale (lookup (transpose A) v) (lookup (transpose B) w)
    p i (pairT l (data p i x)) (pairT l (data p i y))

ipra_subst data
ipra_subst address [subst_pivotRow]
ipra_subst record [subst_label,subst_data]
ipra_subst ratio [subst_scale,subst_data]

theorem lookup_at (T v : PTm 2) (p i l x k : PTm n) :
    Γ ⊢[PRAAx] inst2 (lookup T v) k (pairT l (data p i x)) ≐ inst2 T k (address v p i l x) := by
  ipra_eval [lookup,data,subst_address]
  refine congrInst2 T (.eqRefl k) ?_
  unfold data
  ipra_rw* [fst_pair,snd_pair] using [subst_address]

theorem below (A v : PTm 2) (p i f x : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p) :
    Γ ⊢[PRAAx] lt (record A v p i f x) (degree p i f) :=
  SpreadNeighborPlaces.below _ _ _ _ _ hp

theorem entry (A v B w : PTm 2) (p i f x y l k : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime p)
    (e : Γ ⊢[PRAAx] record A v p i f x ≐ record B w p i f y)
    (hl : Γ ⊢[PRAAx] lt l f) (hk : Γ ⊢[PRAAx] lt k (succ i)) :
    Γ ⊢[PRAAx] rem (inst2 (transpose A) k (address v p i l x)) (p*p) ≐
      rem (ratio A v B w p i l x y * inst2 (transpose B) k (address w p i l y)) (p*p) := by
  have localEq := SpreadNeighborPlaces.at_place _ _ _ _ _ _ _ _ hp e hl
  have r := SpreadNeighborScale.entry _ _ _ _ _ _ _ hp localEq hk
  exact (congrAp2 remF (lookup_at _ _ _ _ _ _ _).eqSymm (.eqRefl _)).eqTrans
    (r.eqTrans (congrAp2 remF (congrMul (.eqRefl _) (lookup_at _ _ _ _ _ _ _)) (.eqRefl _)))

theorem transport (A v B w : PTm 2) (p i f x y l : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime p)
    (e : Γ ⊢[PRAAx] record A v p i f x ≐ record B w p i f y) (hl : Γ ⊢[PRAAx] lt l f) :
    Γ ⊢[PRAAx] multiple (transpose B) (transpose A) p i (address w p i l y)
      (address v p i l x) (ratio A v B w p i l x y) := by
  ipra_enter [hk] with [hp,e,hl] using [Fermat.subst_prime,subst_address,subst_record,subst_ratio]
  exact entry _ _ _ _ _ _ _ _ _ _ _ hp e hl hk

#print axioms below
#print axioms transport

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRecord
