import IPRADerivations.Algebra.DividedPowers.TablePrimeRow
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaParameterCancellation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaKernelForward

/-! # Cancelling one factor p in a constant-table identity

Read the degree-zero coefficient. The error term may be an arbitrary
divided-power table multiplied by p times the parameter. Cancelling p
before projection makes the parameter factor vanish in the residue. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.DividedPowers
open LeanProofs.IPRA.Algebra.DividedPowers.TableRing
open Primes (prime)
open Coefficients
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def packetTableContext (q p D I R S U V d : PTm n)
    (packet : Γ ⊢[PRAAx] parameterPacket q p D I R S U V) : TableContext Γ :=
  let bounds := packet.andE₂.andE₂.andE₂.andE₂.andE₂
  ⟨q, D, R, S, d, packet.andE₂.andE₁, le_trans Common.one_le_two bounds.andE₁,
    bounds.andE₂.andE₁⟩

private theorem exact_scaled_constant (c : TableContext Γ) (a X Y : PTm n)
    (hn : Γ ⊢[PRAAx] le one c.N)
    (eq : tableScalar c a * constantTable c X = tableScalar c a * constantTable c Y) :
    Γ ⊢[PRAAx] scalarVector c.q c.F a X ≐ scalarVector c.q c.F a Y := by
  have fixed (W : PTm n) :
      Γ ⊢[PRAAx] monicMul c.q c.F c.R c.S (unit (monicPacket c.q c.F c.R c.S))
        (scalarVector c.q c.F a W) ≐ scalarVector c.q c.F a W := by
    refine (monic_unit_action _ _ _ _ _ c.hq c.hF c.hR).eqTrans ?_
    refine (scale_mul _ _ _ _ _ (table_modulus_pos c)).eqTrans ?_
    ipra_rw [one_mul] using [subst_scalarVector]
  rw [← constant_table_scale, ← constant_table_scale] at eq
  exact of_table_const_exact c hn (fixed X) (fixed Y) eq

theorem packet_cancel_table (p k D I R S U V d X Y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le two k) (hd : Γ ⊢[PRAAx] le one d)
    (packet : Γ ⊢[PRAAx] parameterPacket (pw p k) p D I R S U V)
    (eq : let q := pw p k
      let c := packetTableContext q p D I R S U V d packet
      let ρ := generatorPower q D R S I
      ∃ Z : Carrier c, tableScalar c p * constantTable c X =
        tableScalar c p * constantTable c Y + tableScalar c p * constantTable c ρ * Z) :
    Γ ⊢[PRAAx] scalarVector p I one X ≐ scalarVector p I one Y := by
  let q := pw p k
  let c := packetTableContext q p D I R S U V d packet
  let ρ := generatorPower q D R S I
  obtain ⟨Z,hZ⟩ := eq
  induction Z using table_ind c
  rename_i T
  have h := congrArg (TableRing.row c zero hd) hZ
  rw [TableRing.row_add, _root_.mul_assoc (tableScalar c p) (constantTable c ρ), TableRing.row_scalar,
    TableRing.row_scalar, TableRing.row_scalar, TableRing.row_act, TableRing.row_constant, TableRing.row_constant, TableRing.row_table] at h
  let W := coeffAdd c.q c.F Y (coeffMul c.q c.F c.R c.S ρ (entry T zero))
  have e : tableScalar c p * constantTable c X = tableScalar c p * constantTable c W := by
    unfold W
    rw [constant_table_add, constant_table_mul, _root_.mul_add]
    exact h
  have dim := packet.andE₂.andE₂.andE₂.andE₂.andE₁
  have small := lt_congr (Common.pw_one p) (.eqRefl _) (WeightedMangoldt.pw_lt_exp hp.andE₁ hk)
  refine (packet_scalar_cancel _ _ _ _ _ _ _ hp (le_trans Common.one_le_two hp.andE₁) small dim
    (exact_scaled_constant c p X W hd e)).eqTrans ?_
  unfold parameterPacket at packet
  ipra_rcases packet as ⟨hp₂,hq,div,hI,_,big,hR,low,root,_⟩
  exact project_difference p q D I R S U W Y (entry T zero) hp₂ hq div hI dim big hR low root (.eqRefl _)

#print axioms packetTableContext
#print axioms packet_cancel_table

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
