import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameCosetMatch

/-! # Coset positions depend only on the matrix residue -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn.CosetTable

open_ipra
open LeanProofs.IPRA.Foundations.FilteredEnumeration
open RationalLatticeBox (rectKey subst_rectKey rectKey_lt)
open RationalMatrixAlgebra (identityMat)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {X M q ctx W G : PTm n} {S : PTm 2}

open RationalIntegralBlocks (integer_mul integer_identity)
open RationalMatrixAlgebra (matMul matMul_id_right)
open RationalLatticeBox (rectKey_congr)
variable {P : CosetTable} {Y H : PTm n}

theorem position_le (hm : Γ ⊢[PRAAx] le one M)
    (x : Γ ⊢[PRAAx] basisLift W G X q) (y : Γ ⊢[PRAAx] basisLift W H Y q)
    (table : Γ ⊢[PRAAx] P.ready M q ctx)
    (e : Γ ⊢[PRAAx] rectKey X q q M ≐ rectKey Y q q M) :
    Γ ⊢[PRAAx] le (P.position X M q ctx) (P.position Y M q ctx) := by
  have unit := integer_identity (Γ := Γ) q
  have iy := y.andE₂.andE₁
  have right := rectKey_congr hm (integer_mul iy unit) iy (matMul_id_right Y q q)
  have stable := stable_of_member table.andE₂.andE₂ unit table.andE₂.andE₁
  have sub := inclusion hm x y table.andE₁ unit (e.eqTrans right.eqSymm) stable
  have le := rank_le_of_included sub (le_of_lt (rectKey_lt X q q hm))
  exact le_congr (.eqRefl _) (congrAp2 _ e (.eqRefl _)) le

theorem position_eq (hm : Γ ⊢[PRAAx] le one M)
    (x : Γ ⊢[PRAAx] basisLift W G X q) (y : Γ ⊢[PRAAx] basisLift W H Y q)
    (table : Γ ⊢[PRAAx] P.ready M q ctx)
    (e : Γ ⊢[PRAAx] rectKey X q q M ≐ rectKey Y q q M) :
    Γ ⊢[PRAAx] P.position X M q ctx ≐ P.position Y M q ctx :=
  le_antisymm (position_le hm x y table e) (position_le hm y x table e.eqSymm)

#print axioms position_eq

end LeanProofs.IPRA.Analysis.RationalSplitColumn.CosetTable
