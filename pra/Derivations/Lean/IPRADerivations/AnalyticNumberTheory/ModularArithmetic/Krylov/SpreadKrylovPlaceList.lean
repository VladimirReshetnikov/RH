import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Krylov.SpreadKrylovPlacePair

/-! Every listed member uses the orbit indexed by its own
first vector. A collision first identifies those indices, so
only two observations from that orbit are needed. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def placeItem (X R Y : PTm 3) (A b h d V W ρ v c : PTm 2) (p N L r t B i : PTm n) :=
  let z := placeKey V p N L t i
  probeData X A v c p N L z ⋏ localData R Y b h d W ρ v c p N L r z i ⋏
    separatesAt R V W p N L t z B i

def placeList (X R Y : PTm 3) (A b h d V W ρ v c : PTm 2) (p N L r t B : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift B) ⟶
    placeItem X R Y A b h d V W ρ v c (Syn.shift p) (Syn.shift N) (Syn.shift L)
      (Syn.shift r) (Syn.shift t) (Syn.shift B) (var 0))

ipra_subst placeItem [subst_probeData]
ipra_subst placeList [Syn.subst_shift,Syn.shift_subst]

theorem place_item (X R Y : PTm 3) (A b h d V W ρ v c : PTm 2) (p N L r t B i : PTm n)
    (l : Γ ⊢[PRAAx] placeList X R Y A b h d V W ρ v c p N L r t B)
    (hi : Γ ⊢[PRAAx] lt i B) : Γ ⊢[PRAAx] placeItem X R Y A b h d V W ρ v c p N L r t B i := by
  ipra_elim l at i with [hi] using [placeList,subst_placeItem]

theorem place_injective (X R Y : PTm 3) (A b h d V W ρ v c : PTm 2) (p r k t B i j : PTm n)
    (hp : Γ ⊢[PRAAx] le two p)
    (l : Γ ⊢[PRAAx] placeList X R Y A b h d V W ρ v c p (succ (r+r)+k) (r+r) r t B)
    (hi : Γ ⊢[PRAAx] lt i j) (hj : Γ ⊢[PRAAx] lt j (pw p (succ (r+r))*B))
    (e : Γ ⊢[PRAAx] placeLabel R b V W A p r k t i ≐ placeLabel R b V W A p r k t j) :
    Γ ⊢[PRAAx] i ≐ j := by
  have hd := Common.pos_of_one_le (pw_one_le (le_trans Common.one_le_two hp) (succ (r+r)))
  have fi := Division.quo_lt_of_lt_mul hd (lt_of_lt_of_le hi (le_of_lt hj))
  have fj := Division.quo_lt_of_lt_mul hd hj
  have a := place_item X R Y A b h d V W ρ v c _ _ _ _ _ _ _ l fi
  have g := place_item X R Y A b h d V W ρ v c _ _ _ _ _ _ _ l fj
  have keys := place_collision _ _ _ _ _ _ _ _ _ _ _ hp e
  have uniq := distinct_at _ _ _ _ _ _ _ _ _ _ _ a.andE₂.andE₂ fj keys.andE₁
  have second := g.andE₂.andE₁
  ipra_rw [← keys.andE₁] at second using [subst_localData]
  exact place_pair X R Y A b h d W ρ v c p r k _ i j hp a.andE₁ a.andE₂.andE₁ second uniq keys.andE₂

#print axioms place_injective

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov
