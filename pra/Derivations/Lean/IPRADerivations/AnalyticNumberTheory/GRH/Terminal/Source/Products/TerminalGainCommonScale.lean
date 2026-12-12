import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalGainColumnBudget
import IPRADerivations.Foundations.SignedSumScale
import IPRADerivations.Core.BinderTactics

/-! At a common denominator, the short gain bound uses the same bare
weighted integer exponents as the long signed place product. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainCommonScale

open_ipra
open LeanProofs.IPRA.Foundations.SignedSumScale (sum_scale)
open LeanProofs.IPRA.SumTactics (inst2_mul)
open TerminalGainFold (rounded roundedWeighted weighted)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem common_scale (a : ZB) (d w : PTm 2) (N x D : PTm n)
    (hd : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      (inst2 d (var 0) (Syn.shift x) ≐ Syn.shift D))) :
    Γ ⊢[PRAAx] ZT.eq ((roundedWeighted a d w).sum N x)
      (ZT.ofNat D*(weighted (rounded a d) w).sum N x) := by
  apply ZT.derive
  rw [ZT.toZ_mul]
  refine sum_scale (roundedWeighted a d w) (weighted (rounded a d) w) N x x (ZT.ofNat D) ?_
  ipra_enter [small]
  have read := hd.allOpen.wk.impE small
  simp only [Syn.shift] at read
  apply ZT.derive
  simp only [roundedWeighted,weighted,ZB.toZ_val,inst2_mul,ZT.toZ_mul,
    ZT.toZ_ofNat,Q.mk_mul,map_mul]
  rw [natEq read]
  ring

theorem cleared_column_gain (g l d w : PTm 2) (N x D E B : PTm n)
    (hD : Γ ⊢[PRAAx] le one D)
    (hd : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      (inst2 d (var 0) (Syn.shift x) ≐ Syn.shift D)))
    (loss : Γ ⊢[PRAAx] le (ap2 (sumF (l*w)) N x) E)
    (charge : Γ ⊢[PRAAx] le (ap2 (sumF (d*w)) N x) B) :
    let gain := ap2 (sumF (g*w)) N x
    Γ ⊢[PRAAx] zle (ZT.ofNat gain-ZT.ofNat E-ZT.ofNat B)
      (ZT.ofNat D*(weighted (rounded ⟨g,l⟩ d) w).sum N x) := by
  intro gain
  have pos : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶ le one (inst2 d (var 0) (Syn.shift x))) := by
    ipra_enter [small] with [positive := hD]
    exact le_congr (.eqRefl _) (hd.allOpen.wk.impE small).eqSymm positive
  have h := TerminalGainColumnBudget.column_gain g l d w N x E B pos loss charge
  have scale := ZT.toZ_eq (common_scale (⟨g,l⟩ : ZB) d w N x D hd)
  apply zle_of_comb (zsl h) ?_ (nn_zsl h)
  rw [zsl_def,← scale]
  let total := (roundedWeighted ⟨g,l⟩ d w).sum N x
  have read : ZT.toZ Γ total = ZT.toZ Γ (ZT.ofNat total.pos-ZT.ofNat total.neg) := by
    rw [ZT.toZ_sub,ZT.toZ_ofNat,ZT.toZ_ofNat]
    rfl
  exact congrArg (fun z => z-ZT.toZ Γ (ZT.ofNat gain-ZT.ofNat E-ZT.ofNat B)) read

#print axioms cleared_column_gain

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainCommonScale
