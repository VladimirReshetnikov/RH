import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumPeriodResidue
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSignedCommonDenominator

/-! The torsion numerator acts on a two-coordinate period lattice. The
matrix records the action of the second integral basis element in any
integral basis of the lattice. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumPeriodAction

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (quotient remainder euclidean)
open RationalArithmetic (add add_guard represents)
open RationalIntegerNormalization (normalize normalize_preserves_value)
open RationalSignedCommonDenominator (rescale add_same represented_normalize)
open TerminalVacuumPeriodResidue (modulus modulus_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- One row of the action of a torsion numerator `a + b*β`.
The first term uses this row's identity coordinate `v`. The two
matrix entries `l,r` are the same row of the action of `β`. -/
def row (a b l r v x y : ZT n) : ZT n := a*v + b*(l*x+r*y)

private theorem row_reduce (N : PTm n) (a b l r v x y : ZT n) (hv hx hy : PTm n)
    (qv qx qy : ZT n)
    (ev : Γ ⊢[PRAAx] ZT.eq v (ZT.ofNat (modulus N)*qv + ZT.ofNat hv))
    (ex : Γ ⊢[PRAAx] ZT.eq x (ZT.ofNat (modulus N)*qx + ZT.ofNat hx))
    (ey : Γ ⊢[PRAAx] ZT.eq y (ZT.ofNat (modulus N)*qy + ZT.ofNat hy)) :
    Γ ⊢[PRAAx] ZT.eq (row a b l r v x y)
      (row a b l r (ZT.ofNat hv) (ZT.ofNat hx) (ZT.ofNat hy) +
        ZT.ofNat (modulus N) * row a b l r qv qx qy) := by
  ipra_lc [row] (ZT.toZ Γ a)*ZT.toZ_eq ev +
    ((ZT.toZ Γ b)*(ZT.toZ Γ l))*ZT.toZ_eq ex + ((ZT.toZ Γ b)*(ZT.toZ Γ r))*ZT.toZ_eq ey

private theorem normalize_reduce (N : PTm n) (u v z : ZT n)
    (hN : Γ ⊢[PRAAx] le one N)
    (e : Γ ⊢[PRAAx] ZT.eq u (v + ZT.ofNat (modulus N)*z)) :
    Γ ⊢[PRAAx] normalize u N ≐
      add (normalize v N) (normalize (ZT.ofNat (two*N)*z) one) := by
  let t := ZT.ofNat (two*N)*z
  have scale : Γ ⊢[PRAAx] represents (normalize t one) (ZT.ofNat (modulus N)*z) N := by
    ipra_lc [represents,t,modulus] ZT.toZ_eq
      (rescale (normalize t one) one N t (normalize_preserves_value _ _ (le_refl one)))
  have total := add_same _ _ N v _ hN (normalize_preserves_value _ _ hN) scale
  have actual : Γ ⊢[PRAAx] represents (add (normalize v N) (normalize t one)) u N := by
    unfold represents at total ⊢
    apply ZT.derive
    have represented := ZT.toZ_eq total
    simp only [ZT.toZ_mul] at represented ⊢
    rw [ZT.toZ_eq e]
    exact represented
  exact (represented_normalize _ _ _ hN (add_guard _ _) actual).eqSymm

/-- After division by the common torsion denominator, a row changes by
`2*N` times the integral row of the signed period quotients. Both
lattice rows use the same two period residues. -/
theorem reduce (N : PTm n) (a b l r v x y : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) :
    let Q := modulus N
    let rv := ZT.ofNat (remainder v Q)
    let rx := ZT.ofNat (remainder x Q)
    let ry := ZT.ofNat (remainder y Q)
    Γ ⊢[PRAAx] normalize (row a b l r v x y) N ≐
      add (normalize (row a b l r rv rx ry) N)
        (normalize (ZT.ofNat (two*N)*row a b l r (quotient v Q) (quotient x Q) (quotient y Q)) one) := by
  intro Q rv rx ry
  have hQ := modulus_positive N hN
  have e := row_reduce N a b l r v x y _ _ _ _ _ _
    (euclidean v Q hQ).andE₁ (euclidean x Q hQ).andE₁ (euclidean y Q hQ).andE₁
  exact normalize_reduce N _ _ _ hN e

#print axioms reduce

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumPeriodAction
