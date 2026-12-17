(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)
(* ======================================================================== *)
(*  UMSTFormal.AdaptiveFoldInfimalProjectionLaws                            *)
(*  (FOLD-INFIMAL-PROJECTION-LAWS) — twin of Lean module.                   *)
(*  Zero Axiom, Parameter or Admitted.                                      *)
(* ======================================================================== *)

From Stdlib Require Import QArith Lqa.
Open Scope Q_scope.

Theorem infimal_projection_zero (phi : Q -> Q -> Q) (phiBar : Q -> Q)
    (hZero : phi 0 0 == 0)
    (hNonneg : forall x, 0 <= phiBar x)
    (hInf : forall x y, phiBar x <= phi x y) :
    phiBar 0 == 0.
Proof.
  pose proof (hNonneg 0) as H1.
  pose proof (hInf 0 0) as H2.
  lra.
Qed.

Theorem infimal_projection_convex (phi : Q -> Q -> Q) (phiBar : Q -> Q)
    (hJointConvex : forall x1 y1 x2 y2 t : Q, 0 <= t -> t <= 1 ->
      phi ((1 - t) * x1 + t * x2) ((1 - t) * y1 + t * y2) <=
        (1 - t) * phi x1 y1 + t * phi x2 y2)
    (hInf : forall x y, phiBar x <= phi x y)
    (x1 y1 x2 y2 t : Q) (ht0 : 0 <= t) (ht1 : t <= 1)
    (hAtt1 : phiBar x1 == phi x1 y1) (hAtt2 : phiBar x2 == phi x2 y2) :
    phiBar ((1 - t) * x1 + t * x2) <= (1 - t) * phiBar x1 + t * phiBar x2.
Proof.
  pose proof (hInf ((1 - t) * x1 + t * x2) ((1 - t) * y1 + t * y2)) as H1.
  pose proof (hJointConvex x1 y1 x2 y2 t ht0 ht1) as H2.
  rewrite <- hAtt1, <- hAtt2 in H2.
  lra.
Qed.

Theorem cochain_commutes_hanging_face_flux (rDelta deltaR f1 f2 : Q)
    (hComm : rDelta == deltaR)
    (hFineSum : deltaR == f1 + f2) :
    rDelta == f1 + f2.
Proof.
  lra.
Qed.

Theorem non_commuting_restriction_refused (rDelta deltaR : Q)
    (hDefect : ~ (rDelta - deltaR == 0)) :
    ~ (rDelta == deltaR).
Proof.
  intro hEq. apply hDefect. lra.
Qed.
