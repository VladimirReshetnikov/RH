import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Krylov.SpreadKrylovPlace
import IPRADerivations.Foundations.GcdSubstitution

/-! Reduce a collision at one place to a comparison of two
matrices with a common first vector. The reference used for the
probe rows may depend on this vector. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov

open_ipra
open LeanProofs.IPRA.Foundations.GcdSubstitution (subst_gcd)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def probeData (X : PTm 3) (A v c : PTm 2) (p N L z : PTm n) :=
  gcd (inst2 c L z) p ≐ one ⋏ vanishes c L z ⋏ reverseRows X A p N L z ⋏
    columns X v p N L z ⋏ moments A v c p N L z

def localData (R Y : PTm 3) (b h d W ρ v c : PTm 2) (p N L r z i : PTm n) :=
  observed W v c p N L z i ⋏ centered R Y b h d W ρ p N L r z (pairT i z)

def distinctPair (R : PTm 3) (W : PTm 2) (p N z i j : PTm n) :=
  equalMod W p N (pairT i z) (pairT j z) ⟶ sameMatrix R p N (pairT i z) (pairT j z) ⟶ i ≐ j

theorem subst_probeData {m : ℕ} (σ : Fin n → PTm m) (X : PTm 3) (A v c : PTm 2) (p N L z : PTm n) :
    (probeData X A v c p N L z).subst σ =
    probeData X A v c (Syn.subst σ p) (Syn.subst σ N) (Syn.subst σ L) (Syn.subst σ z) := by
  simp only [probeData,Fm.subst_and,Fm.subst_eq,subst_gcd,subst_inst2,
    one,PTm.subst_succ,PTm.subst_zero,subst_vanishes,subst_reverseRows,subst_columns,subst_moments]

ipra_subst localData
ipra_subst distinctPair

theorem place_pair (X R Y : PTm 3) (A b h d W ρ v c : PTm 2) (p r k z i j : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) :
    let L := r+r
    let N := succ L+k
    let u := quo i (pw p (succ L))
    let w := quo j (pw p (succ L))
    (Γ ⊢[PRAAx] probeData X A v c p N L z) →
    (Γ ⊢[PRAAx] localData R Y b h d W ρ v c p N L r z u) →
    (Γ ⊢[PRAAx] localData R Y b h d W ρ v c p N L r z w) →
    (Γ ⊢[PRAAx] distinctPair R W p N z u w) →
    (Γ ⊢[PRAAx] joint R b W A p r k z i ≐ joint R b W A p r k z j) → (Γ ⊢[PRAAx] i ≐ j) := by
  intro L N u w ref a g unique e
  unfold probeData at ref
  ipra_rcases ref as ⟨unit,hz,hA,hv,hc⟩
  have same := unjoin _ _ _ _ _ _ _ _ _ _ hp e
  have overlap := share X W A v c p N L z i j hp hA hv hc a.andE₁ g.andE₁
  refine one_to_one _ _ _ _ _ _ _ _ _ _ hp unit hz overlap (.impI ?_) same.andE₂
  have equal := repeated_eq (Γ := equalMod (repeated W) p N (input p L z i) (input p L z j) :: Γ)
    W p N L z i j .hyp0
  exact (unique.wk.impE equal).impE
    (same_relative R Y b h d W ρ p r k z _ _ hp.wk a.andE₂.wk g.andE₂.wk equal same.andE₁.wk)

def separatesAt (R : PTm 3) (V W : PTm 2) (p N L t z B i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift B) ⟶
    Syn.shift z ≐ placeKey V (Syn.shift p) (Syn.shift N) (Syn.shift L) (Syn.shift t) (var 0) ⟶
    distinctPair R W (Syn.shift p) (Syn.shift N) (Syn.shift z) (Syn.shift i) (var 0))

ipra_subst separatesAt [Syn.subst_shift,Syn.shift_subst]

theorem distinct_at (R : PTm 3) (V W : PTm 2) (p N L t z B i j : PTm n)
    (a : Γ ⊢[PRAAx] separatesAt R V W p N L t z B i)
    (hj : Γ ⊢[PRAAx] lt j B) (e : Γ ⊢[PRAAx] z ≐ placeKey V p N L t j) :
    Γ ⊢[PRAAx] distinctPair R W p N z i j := by
  ipra_elim a at j with [hj,e] using [separatesAt,subst_placeKey,subst_distinctPair]

#print axioms place_pair

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov
