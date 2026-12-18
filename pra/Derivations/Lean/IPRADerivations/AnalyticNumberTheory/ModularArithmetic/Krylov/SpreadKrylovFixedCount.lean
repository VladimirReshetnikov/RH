import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Krylov.SpreadKrylovRelative

/-! Count a family with both endpoints fixed, relative to a
single reference frame. Only the actual coordinate matrices
of the listed members must be pairwise distinct modulo p. -/

set_option autoImplicit false
set_option maxHeartbeats 720000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov

open_ipra
open LeanProofs.IPRA.Pigeonhole (phpI phpJ pigeonhole)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def recordBody (U : PTm 3) (b : PTm 2) : PTm 2 :=
  let X := var 1
  record U b (fstT (fstT X)) (sndT (fstT X)) (fstT (sndT X)) (pairT (var 0) (sndT (sndT X)))

def distinctAt (U : PTm 3) (p N z B i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift B) ⟶
    sameMatrix U (Syn.shift p) (Syn.shift N) (pairT (Syn.shift i) (Syn.shift z))
      (pairT (var 0) (Syn.shift z)) ⟶ Syn.shift i ≐ var 0)

def relativeList (U X Y : PTm 3) (v b h d : PTm 2) (p N L r z B : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift B) ⟶
    relative U X Y v b h d (Syn.shift p) (Syn.shift N) (Syn.shift L) (Syn.shift r)
      (Syn.shift z) (pairT (var 0) (Syn.shift z)) ⋏
    distinctAt U (Syn.shift p) (Syn.shift N) (Syn.shift z) (Syn.shift B) (var 0))

ipra_subst distinctAt [Syn.subst_shift,Syn.shift_subst]
ipra_subst relativeList [Syn.subst_shift,Syn.shift_subst]

theorem record_at (U : PTm 3) (b : PTm 2) (p r k z i : PTm n) :
    Γ ⊢[PRAAx] inst2 (recordBody U b) i (args p r k z) ≐ record U b p r k (pairT i z) := by
  unfold args
  ipra_eval [recordBody,subst_record]

theorem record_range (U : PTm 3) (b : PTm 2) (p r k z : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] Permutation.rangeAll (recordBody U b) (capacity p r k) (args p r k z) := by
  unfold Permutation.rangeAll
  ipra_enter [] with [hp] using [subst_args,subst_capacity]
  exact lt_congr (record_at _ _ _ _ _ _ _).eqSymm (.eqRefl _) (record_lt _ _ _ _ _ _ hp)

theorem relative_at (U X Y : PTm 3) (v b h d : PTm 2) (p N L r z B i : PTm n)
    (s : Γ ⊢[PRAAx] relativeList U X Y v b h d p N L r z B) (hi : Γ ⊢[PRAAx] lt i B) :
    Γ ⊢[PRAAx] relative U X Y v b h d p N L r z (pairT i z) ⋏ distinctAt U p N z B i := by
  ipra_elim s at i with [hi] using [relativeList,subst_relative,subst_distinctAt]

theorem count_fixed (U X Y : PTm 3) (v b h d : PTm 2) (p r k z B : PTm n)
    (hp : Γ ⊢[PRAAx] le two p)
    (ref : Γ ⊢[PRAAx] fitted X v h d p (succ (r+r)+k) (r+r) r z)
    (s : Γ ⊢[PRAAx] relativeList U X Y v b h d p (succ (r+r)+k) (r+r) r z B) :
    Γ ⊢[PRAAx] le B (pw p (SpreadDualVolume.upper r k + k*k)) := by
  let i := phpI (recordBody U b) (capacity p r k) (args p r k z)
  let j := phpJ (recordBody U b) (capacity p r k) (args p r k z)
  ipra_rcases pigeonhole (record_range U b p r k z hp) as ⟨hi,hj,e⟩
  have eq : Γ ⊢[PRAAx] record U b p r k (pairT i z) ≐ record U b p r k (pairT j z) :=
    (record_at _ _ _ _ _ _ _).eqSymm.eqTrans (e.eqTrans (record_at _ _ _ _ _ _ _))
  ipra_cases (lt_or_le (capacity p r k) B) as [large,done] with [hp,ref,s,hi,hj,eq]
  · have small := lt_of_le_of_lt hj large
    have a := relative_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ s (lt_of_lt_of_le hi (le_of_lt small))
    have c := relative_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ s small
    have same := relative_injective _ _ _ _ _ _ _ _ _ _ _ _ _ hp ref a.andE₁ c.andE₁ eq
    have uniq := a.andE₂
    have ij : lt (capacity p r k) B :: Γ ⊢[PRAAx] i ≐ j := by
      ipra_elim uniq at j with [small,same] using [distinctAt,subst_sameMatrix]
    exact lt_irrefl j _ (lt_congr ij (.eqRefl _) hi)
  · exact done

#print axioms count_fixed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov
