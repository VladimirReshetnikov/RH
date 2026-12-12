import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumRelativePhaseLabels
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumQuadraticGaussBasis
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumQuadraticCoordinate

/-! At a computed common-conductor phase the quadratic Gauss basis
stays fixed and the relative cyclotomic generator has its prescribed
unit label. The resulting mixed coordinate has the actual trace value. -/

set_option autoImplicit false
set_option maxHeartbeats 190000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumRelativeGaussCoordinate

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open CharacterRootObservation (rootSample subst_rootSample)
open GaussianCoefficientNameBounds (unit)
open GaussianPolynomialMonicCompanion (rowShape)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSyntheticDivision (qmul_congr)
open TerminalVacuumCyclotomicPowers (generator)
open TerminalVacuumRelativePhaseLabels (selected residues cyclotomic_at quadratic_at)
open TerminalVacuumQuadraticCoordinate (sample matrixValue cap)
open TerminalVacuumQuadraticGaussBasis (radius gauss_bound)
open TwistThetaCandidateReadback (primeCharacter subst_primeCharacter)
open TwistThetaOrdinaryGaussRows (gaussSum gaussBody gauss_entry_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def data (P d p z : PTm n) := pairT (pairT P d) (pairT p z)
def term (P d p z i : PTm n) :=
  qmul (primeCharacter d i) (rootSample p (P*d) (rem (P*(z*i)) (P*d)))
def body : PTm 2 := term (fstT (fstT (var 1))) (sndT (fstT (var 1)))
  (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)
def basis (P d p z : PTm n) := sum body d (data P d p z)

ipra_subst data
ipra_subst term [subst_qmul,subst_primeCharacter,subst_rootSample,rem]
ipra_subst basis [subst_data]

private theorem term_at (P d p z i : PTm n) :
    Γ ⊢[PRAAx] inst2 body i (data P d p z) ≐ term P d p z i := by
  simp only [body,inst2,subst_term,subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  unfold data
  have left := fst_pair (Γ := Γ) (pairT P d) (pairT p z)
  have right := snd_pair (Γ := Γ) (pairT P d) (pairT p z)
  ipra_congr (term (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [(congrFst left).eqTrans (fst_pair P d),(congrSnd left).eqTrans (snd_pair P d),
      (congrFst right).eqTrans (fst_pair p z),(congrSnd right).eqTrans (snd_pair p z),.eqRefl i]
    using [subst_term]

/-- The same full-conductor phase that moves the cyclotomic generator
fixes the entire native quadratic Gauss sum, entry by entry. -/
theorem basis_fixed (P d p z : PTm n) (hP : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] lt one d)
    (atD : Γ ⊢[PRAAx] rem z d ≐ one) :
    Γ ⊢[PRAAx] basis P d p z ≐ gaussSum d p := by
  unfold basis TwistThetaOrdinaryGaussRows.gaussSum
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [_hi] with [hP,hd,atD] using [subst_data,rem,subst_ap2,one]
  ipra_scope i sh Δ
  exact (term_at (sh P) (sh d) (sh p) (sh z) i).eqTrans
    ((qmul_congr (.eqRefl _) (quadratic_at (sh P) (sh d) (sh p) (sh z) i hP hd atD)).eqTrans
      (gauss_entry_at (sh d) (sh p) i).eqSymm)

/-- The actual relative unit label yields one common phase packet
with the cyclotomic generator, fixed quadratic basis, and normalized
original coordinate estimate. -/
theorem phase_packet (b d G H k a p t : PTm n)
    (hG : Γ ⊢[PRAAx] rowShape G (phi (succ b)) zero) (hH : Γ ⊢[PRAAx] rowShape H (phi (succ b)) zero)
    (hk : Γ ⊢[PRAAx] le k (succ b)) (hd : Γ ⊢[PRAAx] lt one d)
    (cop : Γ ⊢[PRAAx] gcd (succ b) d ≐ one) (ha : Γ ⊢[PRAAx] lt a (succ b))
    (unitAct : Γ ⊢[PRAAx] gcd a (succ b) ≐ one) :
    let P := succ b
    let z := selected P d a
    let w := basis P d p z
    Γ ⊢[PRAAx] lt z (P*d) ⋏ gcd z (P*d) ≐ one ⋏
      rootSample p (P*d) (rem (d*z) (P*d)) ≐ generator p P a ⋏ w ≐ gaussSum d p ⋏
      distanceBounded (sample G H P k w a t) (matrixValue G H P k (gaussSum d p))
        (phi P*cap G H P (radius d)) (P*unit t) := by
  intro P z w
  have hp := Common.one_le_succ (Γ := Γ) b
  have hd' := le_of_lt hd
  have cert := residues P d a hp hd cop ha unitAct
  have r := AnalyticNumberTheory.CrtBijection.rem_small (Common.pos_of_one_le hp) ha
  have readRoot : Γ ⊢[PRAAx] rootSample p P a ≐ generator p P a := by
    unfold generator
    ipra_congr (rootSample (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl p,.eqRefl P,r.eqSymm] using [subst_rootSample]
  have cyclo := (cyclotomic_at P d a p z hp hd' cert.andE₂.andE₁).eqTrans readRoot
  have fixed := basis_fixed P d p z hp hd cert.andE₂.andE₂.andE₁
  have hw := bound_congr fixed.eqSymm (.eqRefl _) (.eqRefl _) (gauss_bound d p hd')
  have right := LeanProofs.IPRA.DiophantineNumberTheory.Coprime.gcd_comm_one (Common.pos_of_one_le hp) unitAct
  have readValue : Γ ⊢[PRAAx] matrixValue G H P k w ≐ matrixValue G H P k (gaussSum d p) := by
    unfold matrixValue
    exact GaussianRationalSyntheticDivision.qadd_congr (.eqRefl _) (qmul_congr fixed (.eqRefl _))
  have obs := distance_congr (.eqRefl _) readValue (.eqRefl _) (.eqRefl _)
    (TerminalVacuumQuadraticCoordinate.sampled_at_unit b G H k w (radius d) a t hG hH hk right hw)
  exact .andI cert.andE₁ (.andI cert.andE₂.andE₂.andE₂ (.andI cyclo (.andI fixed obs)))

#print axioms basis_fixed
#print axioms phase_packet

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumRelativeGaussCoordinate
