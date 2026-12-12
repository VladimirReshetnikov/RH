import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalWeightedPaid
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalTraceOne

/-! Charge the selected columns of both polynomial blocks the same
signed local shift. After subtracting the source gain, only the
shift remains to be paid by index, gamma and volume. This branch
needs no prime-dependent change of power basis. -/

set_option autoImplicit false
set_option maxHeartbeats 490000
set_option maxRecDepth 6200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalWeightedPair

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalMatrixProductDeterminant (product)
open RationalMonicScalarNorm (multiplicationMatrix)
open RationalPrimeValuation (value ratio value_power value_ratio nonzero)
open RationalScalarPowerGaussianEmbedding (power)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalCrossScalar (shaped ready)
open TerminalEffectiveColumns (columns)
open TerminalEffectivePrice (due)
open TerminalIndexEffective (request)
open TerminalIndexedCompanion (unit)
open TerminalIndexedMatrix (same lift trans symm)
open TerminalLatticeNeutral (right neutral)
open TerminalLatticeUntwisted (isOne)
open TerminalLocalProfile (operator)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalWeightedOrbit (maps)
open TerminalWeightedPaid (margin paid)
open TerminalWeightedPrice (pair reduced)
open TerminalWeightedScalar (matrix)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem action (p X Y m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (e : Γ ⊢[PRAAx] same (lift X m) (lift Y m) m) :
    Γ ⊢[PRAAx] maps X (unit m) Y m := by
  have a := trans (right X m) e
  have b := trans (TerminalLatticeMap.identity p Y m hp).andE₂ (right Y m)
  exact trans a (symm b)

theorem from_columns (a : TerminalCorrectedGram.Data n) (p q r : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one a.degree)
    (hr : Γ ⊢[PRAAx] le r a.columnCount)
    (cols : Γ ⊢[PRAAx] TerminalWeightedPrice.pair p q r a.modulus a.degree a.left a.right a.rowCount a.columnCount a.entryDegree) :
    Γ ⊢[PRAAx] matrix p (power q (r+r)) (multiplicationMatrix a.F a.D a.degree) a.degree := by
  have hd := (ready a.modulus a.degree a.pairing a.columnCount (a.entryDegree+a.entryDegree) hm).andE₂.andE₂
  have w := reduced _ _ _ _ _ _ _ _ _ _ hp hm hr cols
  exact TerminalWeightedStandard.matrix p _ a.F a.D a.degree hp hm
    (shaped _ _) hd (TerminalLocalBasis.field _ _ _ cols.andE₁) w

variable (s : SourceData) (P τ h r u : PTm 1) (G V : ZB)

def multiplier (p x : PTm n) (δ : ZT n) :=
  let cost := δ-s.rounded.val p x
  ratio p cost.pos cost.neg

def fees (p x m : PTm n) (δ : ZT n) :=
  let z := Syn.shift x
  let w := Syn.shift p
  let y := pairT w z
  let need := ZT.ofNat (scalarAt P z*two*scalarAt r z)*ZT.subst (fun i => var i.succ) δ
  let index := ZT.ofNat (two*request s P τ h w z)
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    zle need (index+ZT.ofNat (scalarAt u z)*G.val (var 0) y+V.val (var 0) y))

private theorem cancel (z k : PTm n) (a b cost δ : ZT n)
    (eq : Γ ⊢[PRAAx] ZT.eq b (ZT.ofNat (k+k)*(δ-a)))
    (h : Γ ⊢[PRAAx] zle (ZT.ofNat (z*two*k)*δ) cost) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (z*two*k)*a-cost+ZT.ofNat z*b) (ZT.ofNat zero) := by
  ipra_zle zsl h with -𝔞 z*ZT.toZ_eq eq

theorem funded (p x m : PTm n) (δ : ZT n) (hp : Γ ⊢[PRAAx] prime p)
    (hf : Γ ⊢[PRAAx] fees s P τ h r u G V p x m δ) :
    let c := power (multiplier s p x δ) (scalarAt r x+scalarAt r x)
    Γ ⊢[PRAAx] nonzero c ⋏ margin s P τ h r u G V p x c m := by
  intro c
  let cost := δ-s.rounded.val p x
  have a := value_ratio p cost.pos cost.neg hp
  have b := value_power p (multiplier s p x δ) (scalarAt r x+scalarAt r x) hp a.andE₁
  have e : Γ ⊢[PRAAx] ZT.eq (value p c) (ZT.ofNat (scalarAt r x+scalarAt r x)*cost) := by
    apply ZT.derive
    rw [ZT.toZ_eq b.andE₂,ZT.toZ_mul,ZT.toZ_mul]
    exact congrArg (_ * ·) (ZT.toZ_eq a.andE₂)
  refine .andI b.andE₁ ?_
  unfold margin
  unfold cost at e
  ipra_enter [hi] with [e] using [SignedGammaWindowSelection.Grid.subst_scalarAt]
  ipra_scope i sh Δ shifting [x]
  have data := hf.allOpen.wk.impE hi
  simp only [Syn.shift] at data
  unfold due
  exact cancel (scalarAt P x') _ _ _ _ _ e data

#print axioms from_columns
#print axioms funded

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalWeightedPair
