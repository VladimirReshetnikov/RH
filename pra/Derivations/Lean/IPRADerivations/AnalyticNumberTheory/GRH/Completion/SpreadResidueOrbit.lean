import IPRADerivations.Combinatorics.WeightedTests.SpreadResidueValues
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadResidueReindex

/-! The residue Gram form after translation to the identity. Neither
transitivity nor freeness is needed. The weight has an integer Gram
representation and the two orbits have an invariant pairing. -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueOrbit

open_ipra
open SpreadPositiveGram (dot subst_dot)
open SpreadResidueGram (matrix gain loss entry)
open SpreadResidueKernel (balance range wave)
open SpreadResidueReindex (form form_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def relation (V : ZB3) (w D X Y : PTm 2) (N q L g h s x u y : PTm n) : Fm PTm n :=
  ZT.eq (dot V V L g h x x) (ZT.ofNat (inst2 w s u)) ⋏
  compatible D X Y N q g h s y

ipra_subst relation [ZT.subst_eq,ZT.subst_ofNat,subst_dot]

theorem pair (V : ZB3) (w D X Y : PTm 2) (N q R L g h s t x u y : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (a : Γ ⊢[PRAAx] relation V w D X Y N q L g h s x u y)
    (b : Γ ⊢[PRAAx] relation V w D X Y N q L h g t x u y) :
    let z := pairT R (pairT q y)
    let B := matrix D X Y
    let v := data N q R u y
    ZT.toZ Γ ⟨inst2 (credits w X Y) s v,
      inst2 (debits w D X Y) s v + inst2 (debits w D X Y) t v⟩ =
      ZT.toZ Γ (dot V V L g h x x * dot B B (N*q) g h z z) := by
  have eq := ZT.toZ_eq b.andE₁
  rw [SpreadPositiveGram.flip,ZT.toZ_eq a.andE₁,ZT.toZ_ofNat,ZT.toZ_ofNat] at eq
  have same : Γ ⊢[PRAAx] inst2 w s u ≐ inst2 w t u := by
    apply deriveNat
    exact eq
  dsimp only
  rw [ZT.toZ_mul,ZT.toZ_eq a.andE₁,← ZT.toZ_mul]
  exact pair_values _ _ _ _ _ _ _ _ _ _ _ _ _ hq same a.andE₂ b.andE₂

#print axioms pair

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueOrbit
