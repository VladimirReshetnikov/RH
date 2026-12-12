import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainWeight
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalPlaceTransfer
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalGainCommonScale

/-! Charge the long place sum against the very same rounded prime gain
as the short column. The gain mesh can be fixed before the monic norm
and covers only the original gain support. The archimedean denominator
and the denominator used for the individual floors may differ. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainPrice

open_ipra
open LeanProofs.IPRA.Analysis
open Products (fact)
open PolynomialBisection (zle_scale zle_scale_cancel zle_trans)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalGainCommonScale (cleared_column_gain)
open TerminalGainFold (weighted rounded)
open TerminalGainTable (table horizon)
open TerminalGainWeight (size reads column column_reads mass_eq weight_eq)
open TerminalPlaceReading (error)
open TerminalPlaceSchedule (balance)
open TerminalPlaceTransfer (transfer debit)
open TerminalPlacePrice (mesh)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def charge (a : ZB) (N x D : PTm n) := (num 10+num 4*size a N x)*D

def target (S L E : PTm n) (v b : ZT n) :=
  ZT.ofNat (fact L)*(ZT.ofNat S*(v+ZT.ofNat one-b)+ZT.ofNat (one+E))

theorem price (a : ZB) (w : PTm 2) (N C x D S m M L E : PTm n) (v b : ZT n)
    (hD : Γ ⊢[PRAAx] le one D) (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] le N C) (hM : Γ ⊢[PRAAx] le one M) (hL : Γ ⊢[PRAAx] le (M*N) L)
    (paid : Γ ⊢[PRAAx] le (charge a N x D) (E*M))
    (logs : Γ ⊢[PRAAx] reads w M L N x)
    (gain : Γ ⊢[PRAAx] zle (target S L E v b) (ZT.ofNat D*(weighted a w).sum N x)) :
    let T := table a N C x
    let R := mesh T C m D
    Γ ⊢[PRAAx] balance T C S D R (R*C) v b := by
  intro T R
  have eq : Γ ⊢[PRAAx] debit T C D ≐ charge a N x D :=
    congrMul (congrAdd (.eqRefl _) (congrMul (.eqRefl _)
      ((one_mul _).eqTrans (mass_eq a N C x h)))) (.eqRefl _)
  refine transfer T C S D m M L E v b hD hm hM (horizon a N C x M L hL)
    (le_congr eq.eqSymm (.eqRefl _) paid) ?_
  unfold target at gain
  apply zle_of_comb (zsl gain) ?_ (nn_zsl gain)
  simp only [T,zsl_def,ZT.toZ_add,ZT.toZ_sub,ZT.toZ_mul,ZT.toZ_ofNat,ZT.toZ_eq (weight_eq a w N C x M L h logs),
    ZT.toZ_neg,Q.mk_mul,map_mul]
  ring

theorem from_column (g l d w : PTm 2) (N x D Q U V : PTm n) (b : ZT n)
    (hQ : Γ ⊢[PRAAx] le one Q)
    (hd : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      (inst2 d (var 0) (Syn.shift x) ≐ Syn.shift Q)))
    (loss : Γ ⊢[PRAAx] le (ap2 (sumF (l*w)) N x) U)
    (rounding : Γ ⊢[PRAAx] le (ap2 (sumF (d*w)) N x) V)
    (required : Γ ⊢[PRAAx] zle (ZT.ofNat Q*b)
      (ZT.ofNat D*(ZT.ofNat (ap2 (sumF (g*w)) N x)-ZT.ofNat U-ZT.ofNat V))) :
    Γ ⊢[PRAAx] zle b (ZT.ofNat D*(weighted (rounded ⟨g,l⟩ d) w).sum N x) := by
  have paid := zle_trans required (zle_scale D (cleared_column_gain g l d w N x Q U V hQ hd loss rounding))
  apply zle_scale_cancel hQ
  ipra_zle zsl paid

theorem at_variable (f : PTm 1) : scalarAt f (var 0) = f := by
  have η : (fun _ : Fin 1 => (var 0 : PTm 1)) = var := by funext i; fin_cases i; rfl
  simp only [scalarAt,η,Syn.subst_id]

def harmonic (a : ZB) (N D : PTm 1) :=
  let M := charge a N (var 0) D
  column M (M*N)

theorem paid (a : ZB) (N C D S m : PTm 1) (v b : ZT 1) {Δ : List (Fm PTm 1)}
    (hD : Δ ⊢[PRAAx] le one D) (hm : Δ ⊢[PRAAx] le one m) (h : Δ ⊢[PRAAx] le N C)
    (gain : Δ ⊢[PRAAx] zle (target S (charge a N (var 0) D*N) one v b)
      (ZT.ofNat D*(weighted a (harmonic a N D)).sum N (var 0))) :
    let T := table a N C (var 0)
    let R := mesh T C m D
    Δ ⊢[PRAAx] balance T C S D R (R*C) v b := by
  let M := charge a N (var 0) D
  have pos : Δ ⊢[PRAAx] le one M := by ipra_pos using [M,charge]
  have logs := column_reads (Γ := Δ) M (M*N) N (var 0)
  rw [at_variable,at_variable] at logs
  exact price a _ N C (var 0) D S m M (M*N) one v b hD hm h pos (le_refl _)
    (le_congr (.eqRefl _) (one_mul M).eqSymm (le_refl _)) logs gain

#print axioms price
#print axioms from_column
#print axioms paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainPrice

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalOrbitCeiling.Data

open_ipra
open TerminalGainFold (weighted)
open TerminalGainTable (table)
open TerminalGainPrice (harmonic)

variable {Γ : List (Fm PTm 1)}

def withGains (z : Data) (a : ZB) (N : PTm 1) : Data :=
  {z with caps := table a N z.cutoff (var 0)}

theorem price_of_gain_sum (z : Data) (a : ZB) (N : PTm 1) (b : ZT 1)
    (guards : Γ ⊢[PRAAx] z.guards) (h : Γ ⊢[PRAAx] le N z.cutoff)
    (gain : Γ ⊢[PRAAx] zle
      (TerminalGainPrice.target z.power (TerminalGainPrice.charge a N (var 0) z.denominator*N) one z.exponent b)
      (ZT.ofNat z.denominator*(weighted a (harmonic a N z.denominator)).sum N (var 0))) :
    Γ ⊢[PRAAx] (z.withGains a N).price b :=
  TerminalGainPrice.paid a N z.cutoff z.denominator z.power z.degree z.exponent b
    guards.andE₂.andE₂ guards.andE₁ h gain

#print axioms price_of_gain_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalOrbitCeiling.Data
