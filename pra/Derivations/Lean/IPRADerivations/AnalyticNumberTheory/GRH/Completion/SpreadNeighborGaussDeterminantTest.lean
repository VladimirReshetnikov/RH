import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussPrimitiveDensity

/-! An integral multiple of the signed determinant suffices
for all conductors. Test this positive multiple for coprimality
with (K+1)! once. Taking the multiplier to be the determinant
itself removes the sign without taking square roots. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Family

open_ipra
open LeanProofs.IPRA.Analysis

open GaussianRationalHorner (qmul)
open GaussianScalarDeterminant (scalarDet subst_scalarDet)
open SourceCoefficientReductionSignedScalar (signed subst_signed)
open SpreadNeighborIntegral (integer integral subst_integer subst_integral)
open SpreadNeighborIntegralResidue (holds subst_holds)
open SpreadNeighborScalar (residue subst_residue)
open SpreadNeighborDiscriminantDual (coprime subst_coprime)
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (dvd_fact fact_pos)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (gcd_comm_one coprime_dvd_left)
variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem divide_unit {q N J : PTm n}
    (hq : Γ ⊢[PRAAx] le two q) (bound : Γ ⊢[PRAAx] le q N)
    (hp : Γ ⊢[PRAAx] le one J) (unit : Γ ⊢[PRAAx] coprime J (fact N)) :
    Γ ⊢[PRAAx] coprime J q := by
  have p := Common.pos_of_two_le hq
  have dv := dvd_congr_left p.eqSymm (dvd_fact (le_congr p (.eqRefl _) bound))
  exact gcd_comm_one (Common.pos_of_one_le hp)
    (coprime_dvd_left p dv (gcd_comm_one (fact_pos _) unit))

theorem unit_of_multiple {M d q u J : PTm n} (hq : Γ ⊢[PRAAx] le two q)
    (hM : Γ ⊢[PRAAx] integral M d) (hu : Γ ⊢[PRAAx] integer u)
    (mul : Γ ⊢[PRAAx] qmul (scalarDet M d) u ≐ signed J zero)
    (unit : Γ ⊢[PRAAx] coprime J q) :
    Γ ⊢[PRAAx] coprime (Rank.Cofactor.disc M d q) q := by
  have r := le_trans Common.one_le_two hq
  have v := SpreadNeighborIntegralResidue.multiply r
    (.andI (SpreadNeighborIntegralDeterminant.determinant hM) (.eqRefl _))
    (.andI hu (.eqRefl _))
  ipra_rw [mul] at v using [subst_holds]
  exact PowerResidue.cop_of_sol hq unit
    (v.andE₂.eqSymm.eqTrans (Rank.Cofactor.natural _ _ r).andE₂)

theorem all_units (B : Data) (C : PTm 3) (y u J : PTm n)
    (hM : Γ ⊢[PRAAx] integral (commonMatrix B C y) (inst1 B.D y))
    (hu : Γ ⊢[PRAAx] integer u)
    (mul : Γ ⊢[PRAAx] qmul (scalarDet (commonMatrix B C y) (inst1 B.D y)) u ≐ signed J zero)
    (hp : Γ ⊢[PRAAx] le one J) (unit : Γ ⊢[PRAAx] coprime J (fact (succ (inst1 B.K y)))) :
    Γ ⊢[PRAAx] determinants B C y := by
  unfold determinants
  ipra_enter [hi,hq] with [hM,hu,mul,hp,unit] using [subst_inst1,subst_invertible,subst_integral,
    subst_commonMatrix,subst_integer,subst_signed,subst_scalarDet,subst_coprime,fact]
  have g := le_of_lt hq
  exact unit_of_multiple g hM hu mul (divide_unit g (by ipra_le! with [hi]) hp unit)

#print axioms unit_of_multiple

#print axioms all_units

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Family
