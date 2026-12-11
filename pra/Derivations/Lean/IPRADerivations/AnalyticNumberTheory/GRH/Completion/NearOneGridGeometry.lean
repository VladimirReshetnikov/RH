import IPRADerivations.Core.OrderTactics

/-!
# The fixed-offset mesh for the RH strip

The left edge lies at `1/2 + 1/(256·T)` and the right edge lies at
`1 − 1/(N+1)`. The mesh denominator is divisible by both offset denominators.
These arithmetic proofs supply the strip-covering inequalities and identify
the vertical foot at every column with the corresponding point on the real leg.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NearOneGridGeometry

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" x:max => Groth.ι (IPRA.Q.mk Γ x)

/-- The mesh denominator of the mesh choice: `2·t·(Gn+1)`. -/
abbrev choiceMesh (t Gn : PTm n) : PTm n := two*(t*succ Gn)

/-- A mesh parameter divisible by both `256·T` and the near-one denominator `N+1`. -/
abbrev nearOneMeshParameter (T N t : PTm n) : PTm n := succ N*((num 256*T)*t)

/-- The column at `Re = 1/2 + 1/(256·T)` on the near-one mesh. -/
abbrev choiceFirstColumn (T N t Gn : PTm n) : PTm n :=
  nearOneMeshParameter T N t*succ Gn+choiceMesh (succ N*t) Gn

/-- The column of `Re = 1 − 1/(N+1)` when the mesh parameter is `(N+1)·t`. -/
abbrev choiceLastColumn (N t Gn : PTm n) : PTm n := N*choiceMesh t Gn

/-- The grid starts at a fixed positive offset from the critical line.
The ratio `lo/S` is independent of mesh refinement. -/
theorem near_one_grid_left (T G N t Gn : PTm n) (hG : Γ ⊢[PRAAx] le (num 256*T) G) :
    let S := choiceMesh (nearOneMeshParameter T N t) Gn
    let lo := choiceFirstColumn T N t Gn
    Γ ⊢[PRAAx] le ((num 16*T)*(G*lo+num 15*S)) ((num 8*T+one)*(G*S)+(num 16*T)*G) := by
  dsimp only [choiceFirstColumn, nearOneMeshParameter, choiceMesh]
  ipra_le 480 * 𝔞 T * 𝔞 (succ N) * 𝔞 t * 𝔞 (succ Gn) * sl hG + 16 * 𝔞 T * 𝔞 G

/-- The near-one column reaches the right-hand strip once its start clock reaches the strip width. -/
theorem near_one_grid_right (W N t Gn : PTm n) (hN : Γ ⊢[PRAAx] le W (succ N)) :
    Γ ⊢[PRAAx] le (W*choiceMesh (succ N*t) Gn)
      (W*choiceLastColumn N t Gn+choiceMesh (succ N*t) Gn) := by
  ipra_le! with [hN] using [choiceMesh, choiceLastColumn]

/-- Reading the refined denominator at the right edge recovers the near-one sampling denominator. -/
theorem near_one_mesh_scale (T N t Gn : PTm n) :
    Γ ⊢[PRAAx] choiceMesh (nearOneMeshParameter T N t) Gn ≐
      succ N*choiceMesh ((num 256*T)*t) Gn := by
  dsimp only [nearOneMeshParameter, choiceMesh]
  ipra_ring

/-- The real mesh runs from the near-one column to the first open-half column. At any
intermediate column its computed index is in range and gives the exact vertical foot. -/
theorem near_one_real_leg (T N t Gn i : PTm n)
    (hlo : Γ ⊢[PRAAx] le (choiceFirstColumn T N t Gn) i)
    (hhi : Γ ⊢[PRAAx] le i (choiceLastColumn N ((num 256*T)*t) Gn)) :
    let S := choiceMesh (nearOneMeshParameter T N t) Gn
    let lo := choiceFirstColumn T N t Gn
    let hi := choiceLastColumn N ((num 256*T)*t) Gn
    let len := monus hi lo
    let step := monus hi i
    Γ ⊢[PRAAx] (le step len ⋏ (le len S ⋏ le (S+two*len) (two*hi))) ⋏
      i ≐ monus hi step := by
  intro S lo hi len step
  change Γ ⊢[PRAAx] le lo i at hlo
  change Γ ⊢[PRAAx] le i hi at hhi
  have length : Γ ⊢[PRAAx] hi ≐ lo+len := eq_add_of_le (le_trans hlo hhi)
  have index : Γ ⊢[PRAAx] hi ≐ i+step := eq_add_of_le hhi
  have left : Γ ⊢[PRAAx] le S (two*lo) := by ipra_le! using [S, lo, choiceFirstColumn]
  have right : Γ ⊢[PRAAx] le hi S := by
    ipra_le! using [hi, S, choiceLastColumn, nearOneMeshParameter, choiceMesh]
  have hstep : Γ ⊢[PRAAx] le step len := by
    ipra_le sl hlo with natEq index - natEq length
  have hcut : Γ ⊢[PRAAx] le (S+two*len) (two*hi) := by
    ipra_le sl left with 2 * natEq length
  exact .andI (.andI hstep (.andI (le_trans (Common.monus_le_self _ _) right) hcut))
    (Common.monus_monus_of_le hhi).eqSymm

#print axioms near_one_grid_left
#print axioms near_one_grid_right
#print axioms near_one_mesh_scale
#print axioms near_one_real_leg

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NearOneGridGeometry
