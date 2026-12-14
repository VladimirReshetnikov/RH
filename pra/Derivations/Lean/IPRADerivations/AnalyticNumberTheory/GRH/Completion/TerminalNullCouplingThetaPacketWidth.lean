import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaSignedPacket
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Residue.MonicRemainder

/-! # Changing the projection width of a parameter packet

The generator relation X^D = pU forces every coefficient of the
lower word R of X^D + R to vanish modulo p. The same packet therefore
works at any projection width between one and D.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq' eq_of_dvd' dvd_sub' dvd_trans')
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthMonicTensor (monicPowerWord)
open HeckeColengthResidueAlgebra (fold_length_congr product_congr)
open HeckeColengthResidueSums (scalarVector scalar_vector_at)
open HeckeColengthSelectedDeterminant (residueWordVector residue_word_vector_at)
open MonicProjection (lowZero monic_remainder)
open TerminalRowMultiplicity (subst_digitRows)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem generator_relation (q D R S : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le two D) (hR : Γ ⊢[PRAAx] lt R (pw q D)) :
    Γ ⊢[PRAAx] generatorPower q D R S D ≐ residueWordVector q D (pneg q (D+D) R) := by
  have d := le_trans Common.one_le_two hD
  have e := Common.pos_of_one_le d
  have live : Γ ⊢[PRAAx] lt (pred D) D := le_congr e (.eqRefl _) (le_refl D)
  have atD := MonicBasis.generator_power q D R S (pred D) hq hD hR live
  refine (fold_length_congr (var 1) _ _ _ _ (MonicBasis.basis q D one) e).eqTrans ?_
  refine (monic_power_succ _ _ _ _ _ _).eqTrans ?_
  refine (product_congr _ _ _ atD (.eqRefl _)).eqTrans ?_
  refine (MonicBasis.basis_product q D R S _ _ hq d hR live hD).eqTrans ?_
  have exp := (succ_eq_add_one (pred D)).eqSymm.eqTrans e.eqSymm
  have red := (remAt_congr (.eqRefl q) (.eqRefl D) (.eqRefl D) (.eqRefl R)
    (congrAp2 powF exp (.eqRefl q)) (.eqRefl D)).eqTrans (monic_remainder q D D R hq d hR)
  unfold monicPowerWord
  ipra_rw [red] using [residueWordVector,subst_digitRows]

private theorem relation_low_at (q p D R U j : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hq : Γ ⊢[PRAAx] le one q) (div : Γ ⊢[PRAAx] dvd p q)
    (eq : Γ ⊢[PRAAx] residueWordVector q D (pneg q (D+D) R) ≐ scalarVector q D p U)
    (hj : Γ ⊢[PRAAx] lt j D) :
    Γ ⊢[PRAAx] dvd p (coef q R j) := by
  have pos := Common.pos_of_one_le hp
  have big := Common.pos_of_one_le hq
  have row : Γ ⊢[PRAAx] coef q (pneg q (D+D) R) j ≐ rem (p * entry U j) q :=
    (residue_word_vector_at _ _ _ _ hj).eqSymm.eqTrans
      ((entry_congr eq (.eqRefl j)).eqTrans (scalar_vector_at _ _ _ _ _ hj))
  have sum : Γ ⊢[PRAAx] dvd q (coef q R j + coef q (pneg q (D+D) R) j) :=
    (padd_coef q (D+D) _ _ hq (lt_of_lt_of_le hj (le_add_right _ _))).eqSymm.eqTrans
      ((coef_congr (.eqRefl q) (padd_neg _ _ hq R) (.eqRefl j)).eqTrans (coef_zero_word hq j))
  refine dvd_sub' pos (dvd_trans' pos big div sum) ?_
  refine (congrAp2 remF row (.eqRefl p)).eqTrans ?_
  exact (Division.rem_rem_of_mul pos big (eq_of_dvd' pos div)).eqTrans (dvd_of_eq' pos (.eqRefl _))

theorem packet_low_zero (q p D I R S U V : PTm n)
    (packet : Γ ⊢[PRAAx] parameterPacket q p D I R S U V) :
    Γ ⊢[PRAAx] lowZero p q D R := by
  unfold lowZero
  ipra_enter [hj] with [packet] using [subst_parameterPacket]
  ipra_scope j sh Δ shifting [q,p,D,R,S,U]
  have hp := le_trans Common.one_le_two packet.andE₁
  have hq := packet.andE₂.andE₁
  have div := packet.andE₂.andE₂.andE₁
  have tail := packet.andE₂.andE₂.andE₂.andE₂.andE₂
  have eq := (generator_relation q' D' R' S' hq tail.andE₁ tail.andE₂.andE₁).eqSymm.eqTrans
    tail.andE₂.andE₂.andE₂.andE₁
  exact relation_low_at q' p' D' R' U' j hp (le_trans Common.one_le_two hq) div eq hj

theorem packet_width (q p D I R S U V b : PTm n)
    (packet : Γ ⊢[PRAAx] parameterPacket q p D I R S U V)
    (hb : Γ ⊢[PRAAx] le one b) (hD : Γ ⊢[PRAAx] le b D) :
    Γ ⊢[PRAAx] parameterPacket q p D b R S U V := by
  have tail := packet.andE₂.andE₂.andE₂.andE₂.andE₂
  refine .andI packet.andE₁ (.andI packet.andE₂.andE₁ (.andI packet.andE₂.andE₂.andE₁ ?_))
  refine .andI hb (.andI hD (.andI tail.andE₁ (.andI tail.andE₂.andE₁ ?_)))
  refine .andI ?_ tail.andE₂.andE₂.andE₂
  have low := packet_low_zero _ _ _ _ _ _ _ _ packet
  unfold lowZero at low ⊢
  ipra_enter [hi] with [hD]
  exact low.allOpen.wk.impE (lt_of_lt_of_le hi hD)

#print axioms generator_relation
#print axioms packet_low_zero
#print axioms packet_width

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
