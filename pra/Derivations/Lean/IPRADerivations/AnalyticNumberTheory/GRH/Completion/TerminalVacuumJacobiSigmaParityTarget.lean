import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaParitySource

/-! Every cell of either parity determines a unique pair of original natural indices and directions inside the explicit finite support. -/

set_option autoImplicit false
set_option maxHeartbeats 125000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityTarget

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (quotient subst_quotient)
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr)
open RationalIntegerNormalization (positivePart negativePart positivePart_congr negativePart_congr
  parts_value subst_positivePart subst_negativePart)
open TerminalVacuumJacobiIndex (mode stepIndex subst_mode)
open TerminalVacuumJacobiSigmaParityInverse (bit first second comesFrom readback cover)
open TerminalVacuumJacobiSigmaParityRadius (inBox width support)
open TerminalVacuumJacobiSigmaParityRank (count bound encode)
open TerminalVacuumJacobiSigmaParityIndex (column)
open TerminalVacuumJacobiSigmaParityDecode (decode side number)
local notation "indexOf" => TerminalVacuumJacobiSigmaParityRank.rank
open TerminalVacuumJacobiSigmaParitySource (site retained)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rowIndex (L t u : PTm n) := (⟨t,L⟩ : ZT n)+(⟨u,L⟩ : ZT n)
def colIndex (odd : Bool) (L t u : PTm n) := column odd (⟨t,L⟩ : ZT n) (⟨u,L⟩ : ZT n)

def hit (odd left right : Bool) (N L t u j k : PTm n) (b s : ZT n) :=
  site odd L t u (mode left N b j) (mode right N s k)

theorem unique (odd left right : Bool) (N L t u j k : PTm n) (b s : ZT n)
    (h : Γ ⊢[PRAAx] hit odd left right N L t u j k b s) :
    let x := rowIndex L t u
    let y := colIndex odd L t u
    Γ ⊢[PRAAx] (side N b x ≐ bit left ⋏ number N b x ≐ j) ⋏
      (side N s y ≐ bit right ⋏ number N s y ≐ k) := by
  intro x y
  have a := ZT.toZ_eq h.andE₁
  have c := ZT.toZ_eq h.andE₂
  exact .andI (TerminalVacuumJacobiSigmaParityDecode.inverse left N j b x (ZT.derive a.symm))
    (TerminalVacuumJacobiSigmaParityDecode.inverse right N k s y (ZT.derive c.symm))

private theorem pair (odd left right : Bool) (N L t u j k : PTm n) (b s : ZT n)
    (ht : Γ ⊢[PRAAx] lt t (count L)) (hu : Γ ⊢[PRAAx] lt u (count L))
    (hx : Γ ⊢[PRAAx] ZT.eq (rowIndex L t u) (mode left N b j))
    (hy : Γ ⊢[PRAAx] ZT.eq (colIndex odd L t u) (mode right N s k)) :
    Γ ⊢[PRAAx] (lt j (width N L b s) ⋏ lt k (width N L b s)) ⋏ hit odd left right N L t u j k b s := by
  have h : Γ ⊢[PRAAx] hit odd left right N L t u j k b s :=
    .andI (ZT.derive (ZT.toZ_eq hx).symm) (ZT.derive (ZT.toZ_eq hy).symm)
  exact .andI (support left right _ _ _ _ _ _ (retained odd L t u _ _ ht hu h)) h

def realized (odd : Bool) (N L t u j k : PTm n) (b s : ZT n) :=
  (lt j (width N L b s) ⋏ lt k (width N L b s)) ⋏
    ((hit odd false false N L t u j k b s ⋎ hit odd false true N L t u j k b s) ⋎
     (hit odd true false N L t u j k b s ⋎ hit odd true true N L t u j k b s))

theorem position (odd : Bool) (N L t u : PTm n) (b s : ZT n)
    (ht : Γ ⊢[PRAAx] lt t (count L)) (hu : Γ ⊢[PRAAx] lt u (count L)) :
    Γ ⊢[PRAAx] realized odd N L t u
      (number N b (rowIndex L t u)) (number N s (colIndex odd L t u)) b s := by
  let x := rowIndex L t u
  let y := colIndex odd L t u
  let j := number N b x
  let k := number N s y
  have p := decode (Γ := Γ) N b x
  have q := decode (Γ := Γ) N s y
  refine .orE p (.orE q.wk ?_ ?_) (.orE q.wk ?_ ?_)
  · have z := pair odd false false N L t u j k b s ht.wk.wk hu.wk.wk Prf.hyp1 Prf.hyp0
    exact .andI z.andE₁ (.orI₁ (.orI₁ z.andE₂))
  · have z := pair odd false true N L t u j k b s ht.wk.wk hu.wk.wk Prf.hyp1 Prf.hyp0
    exact .andI z.andE₁ (.orI₁ (.orI₂ z.andE₂))
  · have z := pair odd true false N L t u j k b s ht.wk.wk hu.wk.wk Prf.hyp1 Prf.hyp0
    exact .andI z.andE₁ (.orI₂ (.orI₁ z.andE₂))
  · have z := pair odd true true N L t u j k b s ht.wk.wk hu.wk.wk Prf.hyp1 Prf.hyp0
    exact .andI z.andE₁ (.orI₂ (.orI₂ z.andE₂))

#print axioms unique
#print axioms position

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityTarget
