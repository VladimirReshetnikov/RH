import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumPeriodAction

/-! Both rows of the reduced torsion shift are computed from a single
bounded address. Reading the address is independent of the torsion numerator. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumPeriodRows

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (quotient remainder)
open RationalArithmetic (add represents)
open RationalIntegerNormalization (normalize normalize_preserves_value)
open RationalSignedCommonDenominator (represented_normalize)
open TerminalVacuumPeriodAction (row)
open TerminalVacuumPeriodResidue (address digits modulus modulus_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rowAt (second : Bool) (a b l r x y : ZT n) :=
  row a b l r (if second then y else x) x y

def reduced (second : Bool) (N z : PTm n) (a b l r : ZT n) : ZT n :=
  rowAt second a b l r (ZT.ofNat (rem z (modulus N))) (ZT.ofNat (quo z (modulus N)))

def periodQuotient (second : Bool) (N : PTm n) (a b l r x y : ZT n) : ZT n :=
  rowAt second a b l r (quotient x (modulus N)) (quotient y (modulus N))

private theorem normalized_congr (u v : ZT n) (N : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (e : Γ ⊢[PRAAx] ZT.eq u v) :
    Γ ⊢[PRAAx] normalize u N ≐ normalize v N := by
  have old := normalize_preserves_value u N hN
  have same : Γ ⊢[PRAAx] represents (normalize u N) v N := by
    unfold represents at old ⊢
    apply ZT.derive
    have h := ZT.toZ_eq old
    simp only [ZT.toZ_mul] at h ⊢
    rw [← ZT.toZ_eq e]
    exact h
  exact represented_normalize _ _ _ hN (RationalNormalForm.normalize_well_formed _ _ hN) same

/-- The exact shifted coordinate consists of the finite addressed row
plus a `2*N` multiple of an integral coordinate. -/
theorem at_address (second : Bool) (N : PTm n) (a b l r x y : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) :
    let z := address (modulus N) x y
    Γ ⊢[PRAAx] lt z (modulus N * modulus N) ⋏
      (normalize (rowAt second a b l r x y) N ≐
        add (normalize (reduced second N z a b l r) N)
          (normalize (ZT.ofNat (two*N)*periodQuotient second N a b l r x y) one)) := by
  intro z
  let Q := modulus N
  let u := remainder x Q
  let v := remainder y Q
  have h := digits Q x y (modulus_positive N hN)
  have eq : Γ ⊢[PRAAx] ZT.eq (rowAt second a b l r (ZT.ofNat u) (ZT.ofNat v))
      (reduced second N z a b l r) := by
    apply ZT.derive
    cases second <;> simp only [reduced,rowAt,row,Bool.false_eq_true,if_false,if_true,ZT.toZ_add,ZT.toZ_mul,ZT.toZ_ofNat]
    all_goals rw [natEq h.andE₂.andE₁, natEq h.andE₂.andE₂]
  have read := normalized_congr _ _ N hN eq
  have base : Γ ⊢[PRAAx] normalize (rowAt second a b l r x y) N ≐
      add (normalize (rowAt second a b l r (ZT.ofNat u) (ZT.ofNat v)) N)
        (normalize (ZT.ofNat (two*N)*periodQuotient second N a b l r x y) one) := by
    cases second
    · exact TerminalVacuumPeriodAction.reduce N a b l r x x y hN
    · exact TerminalVacuumPeriodAction.reduce N a b l r y x y hN
  refine .andI h.andE₁ (base.eqTrans ?_)
  ipra_congr (add (var 0) (var 1) : PTm 2)
    with [read,.eqRefl _] using [RationalArithmetic.subst_add]

#print axioms at_address

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumPeriodRows
