import IPRADerivations.Algebra.FiniteSeries.LogWeightRows
import IPRADerivations.Algebra.FiniteSeries.CartesianSums

/-! # Evaluate the two logarithmic integrals and the differential

The input tables are indexed by ordinary degree. Read χ in degrees
p−1+rI and ω in degrees sI. The second integral keeps one summand
per pair (r,s), with the same bounds used by the two single sums. -/

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def logInnerTerm (p h F R S N U Y χ r : PTm n) :=
  let q := pw p h
  let I := pred (pw p two)
  jetAct q F R S N (logInner p h F R S U r (entry χ (pred p + r*I)))
    (jetPower q F R S N Y (p + r*I))
omit [Coefficients] in
ipra_subst logInnerTerm [pw,subst_jetAct,subst_jetPower,subst_logInner,subst_entry]

def logDifferentialTerm (p h F R S N U Y ω s : PTm n) :=
  let q := pw p h
  let I := pred (pw p two)
  jetAct q F R S N (logDifferential p h F R S U s (entry ω (s*I)))
    (jetPower q F R S N Y (s*I))
omit [Coefficients] in
ipra_subst logDifferentialTerm [pw,subst_jetAct,subst_jetPower,subst_logDifferential,subst_entry]

def logOuterTerm (p h F R S N U Y χ ω r s : PTm n) :=
  let q := pw p h
  let I := pred (pw p two)
  jetAct q F R S N (logOuter p h F R S U r s (entry χ (pred p + r*I)) (entry ω (s*I)))
    (jetPower q F R S N Y (succ p + (r+s)*I))
omit [Coefficients] in
ipra_subst logOuterTerm [pw,subst_jetAct,subst_jetPower,subst_logOuter,subst_entry]

def logSumData (p h F R S N U Y a : PTm n) :=
  pairT (tripleData p h F R S N U Y) a
omit [Coefficients] in
ipra_subst logSumData [subst_tripleData]

def logOuterData (p h F R S N d U Y χ ω : PTm n) :=
  logSumData p h F R S N U Y (pairT d (pairT χ ω))
omit [Coefficients] in
ipra_subst logOuterData [subst_logSumData]

private def readLogSum (f : PTm 2 → PTm 2 → PTm 2 → PTm 2 → PTm 2 →
    PTm 2 → PTm 2 → PTm 2 → PTm 2 → PTm 2 → PTm 2) : PTm 2 :=
  let z := fstT (var 1)
  let a := fstT (fstT z)
  let b := sndT (fstT z)
  let c := fstT (sndT z)
  let e := sndT (sndT z)
  f (fstT a) (sndT a) (fstT b) (sndT b) (fstT c) (sndT c)
    (fstT e) (sndT e) (sndT (var 1)) (var 0)

def logInnerBody : PTm 2 := readLogSum logInnerTerm

def logDifferentialBody : PTm 2 := readLogSum logDifferentialTerm

def logOuterBody : PTm 2 :=
  readLogSum fun p h F R S N U Y a i =>
    let M := succ (fstT a)
    logOuterTerm p h F R S N U Y (fstT (sndT a)) (sndT (sndT a)) (quo i M) (rem i M)

theorem log_inner_at (p h F R S N U Y χ r : PTm n) :
    Γ ⊢[PRAAx] inst2 logInnerBody r (logSumData p h F R S N U Y χ) ≐
      logInnerTerm p h F R S N U Y χ r := by
  ipra_eval [logInnerBody,readLogSum,logSumData,tripleData,subst_logInnerTerm]

theorem log_differential_at (p h F R S N U Y ω s : PTm n) :
    Γ ⊢[PRAAx] inst2 logDifferentialBody s (logSumData p h F R S N U Y ω) ≐
      logDifferentialTerm p h F R S N U Y ω s := by
  ipra_eval [logDifferentialBody,readLogSum,logSumData,tripleData,subst_logDifferentialTerm]

theorem log_outer_at (p h F R S N d U Y χ ω i : PTm n) :
    Γ ⊢[PRAAx] inst2 logOuterBody i (logOuterData p h F R S N d U Y χ ω) ≐
      logOuterTerm p h F R S N U Y χ ω (quo i (succ d)) (rem i (succ d)) := by
  ipra_eval [logOuterBody,readLogSum,logOuterData,logSumData,tripleData,subst_logOuterTerm,quo,rem]

def logInnerSum (p h F R S N d U Y χ : PTm n) :=
  jetSum logInnerBody (pw p h) F N (succ d) (logSumData p h F R S N U Y χ)
omit [Coefficients] in
ipra_subst logInnerSum [pw,subst_jetSum,subst_logSumData]

def logDifferentialSum (p h F R S N d U Y ω : PTm n) :=
  jetSum logDifferentialBody (pw p h) F N (succ d) (logSumData p h F R S N U Y ω)
omit [Coefficients] in
ipra_subst logDifferentialSum [pw,subst_jetSum,subst_logSumData]

def logOuterSum (p h F R S N d U Y χ ω : PTm n) :=
  jetSum logOuterBody (pw p h) F N (succ d * succ d) (logOuterData p h F R S N d U Y χ ω)
omit [Coefficients] in
ipra_subst logOuterSum [pw,subst_jetSum,subst_logOuterData]

#print axioms log_inner_at
#print axioms log_differential_at
#print axioms log_outer_at

end LeanProofs.IPRA.Algebra.FiniteSeries
