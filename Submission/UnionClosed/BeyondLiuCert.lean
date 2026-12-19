-- Big O Speedrun smoke fixture: hhmm-umr/union-closed-lean@14fbe62 UnionClosed/BeyondLiuCert.lean, imports renamed to Submission.UnionClosed.*
/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.UnionClosed.IntervalBoxes

/-!
# Kernel-Verified BoxTree Certificate for `0.38272`

This file certifies `0 ≤ M_gap x y` on the entire interior rectangle
`[0.05, 0.985] × [0.25, 0.9995]` (`x ≤ y`) using a 924-leaf `BoxTree`
decomposed into small balanced chunks, every single one verified purely by
Lean 4's kernel (`decide`, ZERO `native_decide`, ZERO `sorry`, standard 3 axioms).
-/

namespace UnionClosed.Interval

open UnionClosed

private def certChunk0 : BoxTree :=
  (.splitX 214276695 (.splitY 478553390 (.splitX 132138347 (.splitX 91069173 (.splitY 364276695 (.splitX 70534586 (.splitY 307138347 .leaf .leaf) .leaf) (.splitX 70534586 .leaf .leaf)) (.splitY 364276695 (.splitY 307138347 .leaf .leaf) (.splitX 111603760 .leaf .leaf))) (.splitY 364276695 (.splitX 173207521 (.splitY 307138347 .leaf .leaf) .leaf) (.splitX 173207521 .leaf .leaf))) (.splitX 132138347 (.splitX 91069173 (.splitX 70534586 (.splitY 592830085 .leaf .leaf) (.splitY 592830085 .leaf .leaf)) (.splitY 592830085 (.splitX 111603760 .leaf .leaf) (.splitX 111603760 .leaf .leaf))) (.splitY 592830085 (.splitX 173207521 .leaf .leaf) (.splitX 173207521 .leaf .leaf)))) (.splitY 478553390 (.splitY 364276695 (.splitX 296415042 (.splitY 307138347 .leaf .leaf) (.splitY 307138347 .leaf .leaf)) (.splitX 296415042 (.splitX 255345868 .leaf .leaf) (.splitY 421415042 .leaf .leaf))) (.splitY 592830085 (.splitX 296415042 (.splitX 255345868 .leaf .leaf) (.splitX 337484216 .leaf (.splitY 535691737 .leaf .leaf))) (.splitX 296415042 (.splitX 255345868 .leaf .leaf) (.splitX 337484216 (.splitY 649968433 .leaf .leaf) (.splitY 649968433 .leaf .leaf))))))

private theorem certChunk0_ok : certChunk0.check 50000000 378553390 250000000 707106781 = true := by
  decide

private def certChunk1 : BoxTree :=
  (.splitX 542830085 (.splitY 364276695 .skip (.splitX 460691737 (.splitY 421415042 .leaf (.splitX 419622563 .leaf .leaf)) (.splitY 421415042 .skip (.splitX 501760911 .leaf .skip)))) .skip)

private theorem certChunk1_ok : certChunk1.check 378553390 707106781 250000000 478553390 = true := by
  decide

private def certChunk2 : BoxTree :=
  (.splitY 592830085 (.splitX 460691737 (.splitY 535691737 (.splitX 419622563 .leaf .leaf) (.splitX 419622563 .leaf .leaf)) (.splitY 535691737 (.splitX 501760911 .leaf .leaf) (.splitX 501760911 .leaf (.splitY 564260911 .leaf .leaf)))) (.splitX 460691737 (.splitY 649968433 (.splitX 419622563 .leaf .leaf) (.splitX 419622563 .leaf .leaf)) (.splitY 649968433 (.splitX 501760911 (.splitX 481226324 .leaf .leaf) (.splitY 621399259 .leaf .leaf)) (.splitX 501760911 (.splitY 678537607 .leaf .leaf) (.splitY 678537607 .leaf .leaf)))))

private theorem certChunk2_ok : certChunk2.check 378553390 542830085 478553390 707106781 = true := by
  decide

private def certChunk3 : BoxTree :=
  (.splitX 624968433 (.splitY 535691737 .skip (.splitX 583899259 (.splitY 564260911 .leaf (.splitX 563364672 .leaf .leaf)) (.splitY 564260911 .skip (.splitX 604433846 .leaf .skip)))) .skip)

private theorem certChunk3_ok : certChunk3.check 542830085 707106781 478553390 592830085 = true := by
  decide

private def certChunk4 : BoxTree :=
  (.splitY 649968433 (.splitX 583899259 (.splitY 621399259 (.splitX 563364672 .leaf .leaf) (.splitX 563364672 .leaf .leaf)) (.splitY 621399259 (.splitX 604433846 (.splitY 607114672 .leaf .leaf) (.splitY 607114672 .leaf .leaf)) (.splitX 604433846 (.splitY 635683846 .leaf .leaf) (.splitY 635683846 .leaf (.splitX 614701139 .leaf .leaf))))) (.splitX 583899259 (.splitY 678537607 (.splitX 563364672 .leaf .leaf) (.splitX 563364672 .leaf .leaf)) (.splitY 678537607 (.splitX 604433846 (.splitY 664253020 .leaf .leaf) (.splitY 664253020 (.splitX 614701139 .leaf .leaf) (.splitX 614701139 .leaf .leaf))) (.splitX 604433846 (.splitY 692822194 .leaf .leaf) (.splitY 692822194 (.splitX 614701139 .leaf .leaf) (.splitX 614701139 .leaf .leaf))))))

private theorem certChunk4_ok : certChunk4.check 542830085 624968433 592830085 707106781 = true := by
  decide

private def certChunk5 : BoxTree :=
  (.splitX 666037607 (.splitY 621399259 .skip (.splitX 645503020 (.splitY 635683846 (.splitX 635235726 .leaf .leaf) (.splitX 635235726 .leaf (.splitY 642826139 .leaf .leaf))) (.splitY 635683846 .skip (.splitX 655770313 (.splitY 642826139 .skip .leaf) .skip)))) .skip)

private theorem certChunk5_ok : certChunk5.check 624968433 707106781 592830085 649968433 = true := by
  decide

private def certChunk6 : BoxTree :=
  (.splitX 645503020 (.splitY 664253020 (.splitX 635235726 .leaf (.splitY 657110726 .leaf .leaf)) (.splitX 635235726 (.splitX 630102079 .leaf .leaf) (.splitY 671395313 .leaf .leaf))) (.splitY 664253020 (.splitX 655770313 (.splitY 657110726 (.splitX 650636666 .leaf .leaf) (.splitX 650636666 .leaf .leaf)) (.splitY 657110726 (.splitX 660903960 .leaf .skip) (.splitX 660903960 (.splitY 660681873 .leaf .leaf) (.splitY 660681873 .skip .leaf)))) (.splitX 655770313 (.splitY 671395313 (.splitX 650636666 .leaf .leaf) (.splitX 650636666 .leaf .leaf)) (.splitY 671395313 (.splitX 660903960 (.splitY 667824166 .leaf .leaf) (.splitY 667824166 .leaf (.splitX 663470783 .leaf .leaf))) (.splitX 660903960 (.splitY 674966460 .leaf .leaf) (.splitY 674966460 (.splitX 663470783 .leaf .leaf) (.splitX 663470783 .leaf .leaf)))))))

private theorem certChunk6_ok : certChunk6.check 624968433 666037607 649968433 678537607 = true := by
  decide

private def certChunk7 : BoxTree :=
  (.splitX 645503020 (.splitY 692822194 (.splitX 635235726 .leaf (.splitY 685679900 .leaf .leaf)) (.splitX 635235726 .leaf (.splitY 699964487 .leaf .leaf))) (.splitY 692822194 (.splitX 655770313 (.splitY 685679900 (.splitX 650636666 .leaf .leaf) (.splitX 650636666 .leaf .leaf)) (.splitY 685679900 (.splitX 660903960 (.splitY 682108753 .leaf .leaf) (.splitY 682108753 (.splitX 663470783 .leaf .leaf) (.splitX 663470783 .leaf .leaf))) (.splitX 660903960 (.splitY 689251047 .leaf .leaf) (.splitY 689251047 .leaf .leaf)))) (.splitX 655770313 (.splitY 699964487 (.splitX 650636666 .leaf .leaf) .leaf) (.splitY 699964487 (.splitX 660903960 .leaf .leaf) (.splitX 660903960 .leaf .leaf)))))

private theorem certChunk7_ok : certChunk7.check 624968433 666037607 678537607 707106781 = true := by
  decide

private def certChunk8 : BoxTree :=
  (.splitX 686572194 (.splitY 664253020 .skip (.splitX 676304900 (.splitY 671395313 (.splitX 671171253 (.splitY 667824166 (.splitX 668604430 .leaf .skip) (.splitX 668604430 .leaf .leaf)) (.splitY 667824166 .skip (.splitX 673738076 (.splitY 669609739 .skip .leaf) .skip))) (.splitX 671171253 (.splitY 674966460 (.splitX 668604430 .leaf (.splitY 673180886 .leaf .leaf)) (.splitX 668604430 .leaf (.splitY 676752033 .leaf .leaf))) (.splitY 674966460 (.splitX 673738076 (.splitY 673180886 .leaf .leaf) (.splitY 673180886 .skip (.splitX 675021488 .leaf .skip))) (.splitX 673738076 (.splitY 676752033 (.splitX 672454664 .leaf .leaf) (.splitX 672454664 .leaf .leaf)) (.splitY 676752033 (.splitX 675021488 .leaf .leaf) (.splitX 675021488 .leaf .leaf)))))) (.splitY 671395313 .skip (.splitX 681438547 (.splitY 674966460 .skip (.splitX 678871723 (.splitY 676752033 (.splitX 677588311 .leaf .skip) (.splitX 677588311 .leaf .leaf)) .skip)) .skip)))) .skip)

private theorem certChunk8_ok : certChunk8.check 666037607 707106781 649968433 678537607 = true := by
  decide

private def certChunk9 : BoxTree :=
  (.splitY 685679900 (.splitX 671171253 (.splitY 682108753 (.splitX 668604430 .leaf (.splitY 680323180 .leaf .leaf)) (.splitX 668604430 .leaf (.splitY 683894326 .leaf .leaf))) (.splitY 682108753 (.splitX 673738076 (.splitY 680323180 (.splitX 672454664 .leaf .leaf) .leaf) (.splitY 680323180 (.splitX 675021488 .leaf .leaf) (.splitX 675021488 .leaf .leaf))) (.splitX 673738076 (.splitY 683894326 .leaf .leaf) (.splitY 683894326 (.splitX 675021488 .leaf .leaf) .leaf)))) (.splitX 671171253 (.splitY 689251047 (.splitX 668604430 .leaf .leaf) .leaf) (.splitY 689251047 (.splitX 673738076 .leaf (.splitY 687465473 .leaf .leaf)) (.splitX 673738076 .leaf .leaf))))

private theorem certChunk9_ok : certChunk9.check 666037607 676304900 678537607 692822194 = true := by
  decide

private def certChunk10 : BoxTree :=
  (.splitY 685679900 (.splitX 681438547 (.splitY 682108753 (.splitX 678871723 (.splitY 680323180 (.splitX 677588311 .leaf .leaf) (.splitX 677588311 .leaf .leaf)) (.splitY 680323180 (.splitX 680155135 .leaf .leaf) (.splitX 680155135 .leaf .leaf))) (.splitX 678871723 (.splitY 683894326 (.splitX 677588311 .leaf .leaf) .leaf) (.splitY 683894326 (.splitX 680155135 .leaf .leaf) .leaf))) (.splitY 682108753 (.splitX 684005370 (.splitY 680323180 .skip (.splitX 682721958 .leaf .skip)) .skip) (.splitX 684005370 (.splitY 683894326 (.splitX 682721958 .leaf .leaf) .leaf) (.splitY 683894326 .skip .leaf)))) (.splitX 681438547 (.splitY 689251047 (.splitX 678871723 (.splitY 687465473 .leaf .leaf) (.splitY 687465473 .leaf .leaf)) (.splitX 678871723 .leaf .leaf)) (.splitY 689251047 (.splitX 684005370 (.splitY 687465473 .leaf .leaf) (.splitY 687465473 .leaf .leaf)) (.splitX 684005370 .leaf .leaf))))

private theorem certChunk10_ok : certChunk10.check 676304900 686572194 678537607 692822194 = true := by
  decide

private def certChunk11 : BoxTree :=
  (.splitX 676304900 (.splitY 699964487 (.splitX 671171253 (.splitY 696393340 .leaf .leaf) (.splitY 696393340 .leaf .leaf)) (.splitX 671171253 .leaf .leaf)) (.splitY 699964487 (.splitX 681438547 (.splitY 696393340 (.splitX 678871723 .leaf .leaf) .leaf) (.splitY 696393340 .leaf .leaf)) (.splitX 681438547 .leaf .leaf)))

private theorem certChunk11_ok : certChunk11.check 666037607 686572194 692822194 707106781 = true := by
  decide

private def certChunk12 : BoxTree :=
  (.splitY 692822194 (.splitX 696839487 (.splitY 685679900 .skip (.splitX 691705840 (.splitY 689251047 (.splitX 689139017 .leaf .leaf) (.splitX 689139017 .leaf .leaf)) (.splitY 689251047 .skip .leaf))) .skip) (.splitX 696839487 (.splitY 699964487 (.splitX 691705840 (.splitY 696393340 .leaf .leaf) (.splitY 696393340 .leaf .leaf)) (.splitX 691705840 .leaf .leaf)) (.splitY 699964487 (.splitX 701973134 (.splitY 696393340 .skip .leaf) .skip) (.splitX 701973134 .leaf .leaf))))

private theorem certChunk12_ok : certChunk12.check 686572194 707106781 678537607 707106781 = true := by
  decide

private def certChunk13 : BoxTree :=
  (.splitX 214276695 (.splitX 132138347 (.splitX 91069173 (.splitX 70534586 (.splitX 60267293 (.splitX 55133646 .leaf .leaf) (.splitX 65400939 .leaf .leaf)) (.splitX 80801879 (.splitX 75668232 .leaf .leaf) (.splitX 85935526 .leaf .leaf))) (.splitX 111603760 (.splitX 101336466 .leaf .leaf) (.splitX 121871053 .leaf .leaf))) (.splitX 173207521 (.splitX 152672934 (.splitX 142405640 .leaf .leaf) (.splitX 162940227 .leaf .leaf)) (.splitX 193742108 (.splitX 183474814 .leaf .leaf) (.splitX 204009401 .leaf .leaf)))) (.splitX 296415042 (.splitX 255345868 (.splitX 234811281 (.splitX 224543988 .leaf .leaf) (.splitX 245078574 .leaf .leaf)) (.splitX 275880455 (.splitX 265613161 .leaf .leaf) .leaf)) (.splitX 337484216 (.splitX 316949629 .leaf .leaf) (.splitX 358018803 .leaf .leaf))))

private theorem certChunk13_ok : certChunk13.check 50000000 378553390 707106781 707106782 = true := by
  decide

private def certChunk14 : BoxTree :=
  (.splitX 460691737 (.splitX 419622563 (.splitX 399087976 .leaf (.splitX 409355269 .leaf .leaf)) (.splitX 440157150 (.splitX 429889856 .leaf .leaf) (.splitX 450424443 .leaf .leaf))) (.splitX 501760911 (.splitX 481226324 (.splitX 470959030 .leaf .leaf) (.splitX 491493617 .leaf .leaf)) (.splitX 522295498 (.splitX 512028204 .leaf .leaf) (.splitX 532562791 .leaf .leaf))))

private theorem certChunk14_ok : certChunk14.check 378553390 542830085 707106781 707106782 = true := by
  decide

private def certChunk15 : BoxTree :=
  (.splitX 583899259 (.splitX 563364672 (.splitX 553097378 .leaf (.splitX 558231025 .leaf .leaf)) (.splitX 573631965 (.splitX 568498318 .leaf .leaf) (.splitX 578765612 .leaf .leaf))) (.splitX 604433846 (.splitX 594166552 (.splitX 589032905 .leaf .leaf) (.splitX 599300199 (.splitX 596733375 .leaf .leaf) (.splitX 601867022 .leaf .leaf))) (.splitX 614701139 (.splitX 609567492 (.splitX 607000669 .leaf .leaf) (.splitX 612134315 .leaf .leaf)) (.splitX 619834786 (.splitX 617267962 .leaf .leaf) (.splitX 622401609 .leaf .leaf)))))

private theorem certChunk15_ok : certChunk15.check 542830085 624968433 707106781 707106782 = true := by
  decide

private def certChunk16 : BoxTree :=
  (.splitX 645503020 (.splitX 635235726 (.splitX 630102079 (.splitX 627535256 .leaf (.splitX 628818667 .leaf .leaf)) (.splitX 632668902 (.splitX 631385490 .leaf .leaf) (.splitX 633952314 .leaf .leaf))) (.splitX 640369373 (.splitX 637802549 (.splitX 636519137 .leaf .leaf) (.splitX 639085961 .leaf .leaf)) (.splitX 642936196 (.splitX 641652784 .leaf .leaf) (.splitX 644219608 .leaf .leaf)))) (.splitX 655770313 (.splitX 650636666 (.splitX 648069843 (.splitX 646786431 .leaf .leaf) (.splitX 649353254 .leaf .leaf)) (.splitX 653203489 (.splitX 651920077 .leaf (.splitX 652561783 .leaf .leaf)) (.splitX 654486901 (.splitX 653845195 .leaf .leaf) (.splitX 655128607 .leaf .leaf)))) (.splitX 660903960 (.splitX 658337136 (.splitX 657053724 (.splitX 656412018 .leaf .leaf) (.splitX 657695430 .leaf .leaf)) (.splitX 659620548 (.splitX 658978842 .leaf .leaf) (.splitX 660262254 .leaf .leaf))) (.splitX 663470783 (.splitX 662187371 (.splitX 661545665 .leaf .leaf) (.splitX 662829077 .leaf .leaf)) (.splitX 664754195 (.splitX 664112489 .leaf .leaf) (.splitX 665395901 .leaf .leaf))))))

private theorem certChunk16_ok : certChunk16.check 624968433 666037607 707106781 707106782 = true := by
  decide

private def certChunk17 : BoxTree :=
  (.splitX 671171253 (.splitX 668604430 (.splitX 667321018 (.splitX 666679312 .leaf .leaf) (.splitX 667962724 .leaf .leaf)) (.splitX 669887841 (.splitX 669246135 .leaf .leaf) (.splitX 670529547 .leaf .leaf))) (.splitX 673738076 (.splitX 672454664 (.splitX 671812958 .leaf .leaf) (.splitX 673096370 .leaf .leaf)) (.splitX 675021488 (.splitX 674379782 .leaf .leaf) (.splitX 675663194 (.splitX 675342341 .leaf .leaf) (.splitX 675984047 .leaf .leaf)))))

private theorem certChunk17_ok : certChunk17.check 666037607 676304900 707106781 707106782 = true := by
  decide

private def certChunk18 : BoxTree :=
  (.splitX 681438547 (.splitX 678871723 (.splitX 677588311 (.splitX 676946605 (.splitX 676625752 .leaf .leaf) (.splitX 677267458 .leaf .leaf)) (.splitX 678230017 (.splitX 677909164 .leaf .leaf) (.splitX 678550870 .leaf .leaf))) (.splitX 680155135 (.splitX 679513429 (.splitX 679192576 .leaf .leaf) (.splitX 679834282 .leaf .leaf)) (.splitX 680796841 (.splitX 680475988 .leaf .leaf) (.splitX 681117694 .leaf .leaf)))) (.splitX 684005370 (.splitX 682721958 (.splitX 682080252 (.splitX 681759399 .leaf .leaf) (.splitX 682401105 .leaf .leaf)) (.splitX 683363664 (.splitX 683042811 .leaf .leaf) (.splitX 683684517 .leaf .leaf))) (.splitX 685288782 (.splitX 684647076 (.splitX 684326223 .leaf .leaf) (.splitX 684967929 .leaf .leaf)) (.splitX 685930488 (.splitX 685609635 .leaf .leaf) (.splitX 686251341 .leaf .leaf)))))

private theorem certChunk18_ok : certChunk18.check 676304900 686572194 707106781 707106782 = true := by
  decide

private def certChunk19 : BoxTree :=
  (.splitX 691705840 (.splitX 689139017 (.splitX 687855605 (.splitX 687213899 (.splitX 686893046 .leaf .leaf) (.splitX 687534752 .leaf .leaf)) (.splitX 688497311 (.splitX 688176458 .leaf .leaf) (.splitX 688818164 .leaf .leaf))) (.splitX 690422428 (.splitX 689780722 (.splitX 689459869 .leaf .leaf) (.splitX 690101575 .leaf .leaf)) (.splitX 691064134 (.splitX 690743281 .leaf .leaf) (.splitX 691384987 .leaf .leaf)))) (.splitX 694272663 (.splitX 692989251 (.splitX 692347545 (.splitX 692026692 .leaf .leaf) (.splitX 692668398 .leaf .leaf)) (.splitX 693630957 (.splitX 693310104 .leaf .leaf) (.splitX 693951810 .leaf .leaf))) (.splitX 695556075 (.splitX 694914369 (.splitX 694593516 .leaf .leaf) (.splitX 695235222 .leaf .leaf)) (.splitX 696197781 (.splitX 695876928 .leaf .leaf) (.splitX 696518634 .leaf .leaf)))))

private theorem certChunk19_ok : certChunk19.check 686572194 696839487 707106781 707106782 = true := by
  decide

private def certChunk20 : BoxTree :=
  (.splitX 701973134 (.splitX 699406310 (.splitX 698122898 (.splitX 697481192 (.splitX 697160339 .leaf .leaf) .leaf) (.splitX 698764604 .leaf .leaf)) (.splitX 700689722 (.splitX 700048016 .leaf .leaf) (.splitX 701331428 .leaf .leaf))) (.splitX 704539957 (.splitX 703256545 (.splitX 702614839 .leaf .leaf) (.splitX 703898251 .leaf .leaf)) (.splitX 705823369 (.splitX 705181663 .leaf .leaf) (.splitX 706465075 .leaf .leaf))))

private theorem certChunk20_ok : certChunk20.check 696839487 707106781 707106781 707106782 = true := by
  decide

private def certChunk21 : BoxTree :=
  (.splitX 214276695 (.splitX 132138347 (.splitX 91069173 (.splitX 70534586 (.splitY 780205086 .leaf .leaf) .leaf) (.splitY 780205086 .leaf .leaf)) (.splitX 173207521 (.splitY 780205086 .leaf .leaf) (.splitY 780205086 .leaf .leaf))) (.splitX 296415042 (.splitY 780205086 (.splitX 255345868 .leaf .leaf) (.splitX 255345868 .leaf .leaf)) (.splitY 780205086 (.splitX 337484216 .leaf .leaf) (.splitX 337484216 .leaf .leaf))))

private theorem certChunk21_ok : certChunk21.check 50000000 378553390 707106782 853303391 = true := by
  decide

private def certChunk22 : BoxTree :=
  (.splitX 460691737 (.splitY 780205086 (.splitX 419622563 .leaf (.splitY 743655934 .leaf .leaf)) (.splitX 419622563 .leaf .leaf)) (.splitY 780205086 (.splitX 501760911 (.splitY 743655934 .leaf .leaf) (.splitY 743655934 (.splitX 522295498 .leaf .leaf) .leaf)) (.splitX 501760911 (.splitY 816754238 .leaf .leaf) (.splitY 816754238 .leaf .leaf))))

private theorem certChunk22_ok : certChunk22.check 378553390 542830085 707106782 853303391 = true := by
  decide

private def certChunk23 : BoxTree :=
  (.splitX 583899259 (.splitY 743655934 (.splitX 563364672 .leaf (.splitY 725381358 .leaf .leaf)) (.splitX 563364672 .leaf .leaf)) (.splitY 743655934 (.splitX 604433846 (.splitY 725381358 .leaf .leaf) (.splitY 725381358 (.splitX 614701139 .leaf .leaf) .leaf)) (.splitX 604433846 .leaf (.splitY 761930510 .leaf .leaf))))

private theorem certChunk23_ok : certChunk23.check 542830085 624968433 707106782 780205086 = true := by
  decide

private def certChunk24 : BoxTree :=
  (.splitY 743655934 (.splitX 666037607 (.splitX 645503020 (.splitY 725381358 (.splitX 635235726 .leaf (.splitY 716244070 .leaf .leaf)) (.splitX 635235726 .leaf .leaf)) (.splitY 725381358 (.splitX 655770313 (.splitY 716244070 .leaf .leaf) (.splitY 716244070 .leaf .leaf)) (.splitY 734518646 (.splitX 655770313 .leaf .leaf) .leaf))) (.splitY 725381358 (.splitX 686572194 (.splitY 716244070 (.splitX 676304900 (.splitY 711675426 .leaf .leaf) (.splitY 711675426 .leaf .leaf)) (.splitX 676304900 .leaf .leaf)) (.splitY 716244070 (.splitX 696839487 (.splitY 711675426 .leaf .leaf) (.splitY 711675426 .leaf .leaf)) (.splitX 696839487 .leaf .leaf))) (.splitX 686572194 (.splitY 734518646 (.splitX 676304900 .leaf .leaf) (.splitX 676304900 .leaf .leaf)) (.splitY 734518646 (.splitX 696839487 .leaf .leaf) (.splitX 696839487 .leaf .leaf))))) (.splitX 666037607 (.splitY 761930510 (.splitX 645503020 .leaf (.splitY 752793222 .leaf .leaf)) (.splitX 645503020 .leaf .leaf)) (.splitY 761930510 (.splitX 686572194 (.splitY 752793222 .leaf .leaf) (.splitY 752793222 .leaf .leaf)) (.splitX 686572194 .leaf .leaf))))

private theorem certChunk24_ok : certChunk24.check 624968433 707106781 707106782 780205086 = true := by
  decide

private def certChunk25 : BoxTree :=
  (.splitX 624968433 (.splitY 816754238 (.splitX 583899259 .leaf (.splitY 798479662 .leaf .leaf)) (.splitX 583899259 .leaf .leaf)) (.splitY 816754238 (.splitX 666037607 (.splitY 798479662 (.splitX 645503020 .leaf .leaf) .leaf) (.splitY 798479662 (.splitX 686572194 .leaf .leaf) (.splitX 686572194 .leaf .leaf))) (.splitX 666037607 (.splitY 835028814 .leaf .leaf) (.splitY 835028814 .leaf .leaf))))

private theorem certChunk25_ok : certChunk25.check 542830085 707106781 780205086 853303391 = true := by
  decide

private def certChunk26 : BoxTree :=
  (.splitX 214276695 (.splitX 132138347 (.splitX 91069173 (.splitX 70534586 .leaf .leaf) .leaf) (.splitX 173207521 .leaf .leaf)) (.splitX 296415042 (.splitX 255345868 .leaf .leaf) (.splitX 337484216 .leaf .leaf)))

private theorem certChunk26_ok : certChunk26.check 50000000 378553390 853303391 926401695 = true := by
  decide

private def certChunk27 : BoxTree :=
  (.splitY 962950847 (.splitX 132138347 (.splitX 91069173 (.splitX 70534586 .leaf .leaf) .leaf) (.splitX 173207521 .leaf .leaf)) (.splitY 981225423 (.splitX 132138347 (.splitX 91069173 (.splitX 70534586 .leaf .leaf) .leaf) (.splitX 173207521 .leaf .leaf)) (.splitX 132138347 (.splitY 990362711 (.splitX 91069173 (.splitX 70534586 .leaf .leaf) .leaf) (.splitX 91069173 (.splitY 994931355 (.splitX 70534586 .leaf .leaf) (.splitX 70534586 (.splitY 997215677 .leaf (.splitX 60267293 .leaf .leaf)) (.splitY 997215677 .leaf (.splitY 998357838 .leaf .leaf)))) (.splitY 994931355 .leaf (.splitY 997215677 .leaf (.splitX 111603760 (.splitY 998357838 .leaf .leaf) .leaf))))) (.splitY 990362711 (.splitX 173207521 .leaf .leaf) (.splitY 994931355 (.splitX 173207521 .leaf .leaf) (.splitX 173207521 (.splitY 997215677 .leaf (.splitY 998357838 .leaf (.splitX 152672934 .leaf .leaf))) (.splitY 997215677 .leaf (.splitY 998357838 .leaf .leaf))))))))

private theorem certChunk27_ok : certChunk27.check 50000000 214276695 926401695 999500000 = true := by
  decide

private def certChunk28 : BoxTree :=
  (.splitY 962950847 (.splitX 296415042 .leaf .leaf) (.splitY 981225423 (.splitX 296415042 .leaf .leaf) (.splitY 990362711 (.splitX 296415042 .leaf .leaf) (.splitX 296415042 (.splitY 994931355 .leaf (.splitY 997215677 (.splitX 255345868 .leaf .leaf) (.splitX 255345868 (.splitY 998357838 .leaf .leaf) .leaf))) (.splitY 994931355 .leaf (.splitY 997215677 .leaf (.splitX 337484216 .leaf .leaf)))))))

private theorem certChunk28_ok : certChunk28.check 214276695 378553390 926401695 999500000 = true := by
  decide

private def certChunk29 : BoxTree :=
  (.splitY 926401695 (.splitX 542830085 (.splitX 460691737 (.splitY 889852543 .leaf .leaf) (.splitY 889852543 (.splitX 501760911 .leaf .leaf) .leaf)) (.splitX 624968433 (.splitY 889852543 (.splitX 583899259 .leaf .leaf) (.splitX 583899259 .leaf .leaf)) (.splitY 889852543 (.splitX 666037607 .leaf (.splitY 871577967 .leaf .leaf)) (.splitX 666037607 .leaf .leaf)))) (.splitY 962950847 (.splitX 542830085 (.splitX 460691737 .leaf .leaf) (.splitX 624968433 (.splitX 583899259 .leaf .leaf) (.splitX 666037607 .leaf .leaf))) (.splitY 981225423 (.splitX 542830085 (.splitX 460691737 .leaf .leaf) (.splitX 624968433 .leaf .leaf)) (.splitX 542830085 (.splitY 990362711 (.splitX 460691737 .leaf .leaf) (.splitY 994931355 (.splitX 460691737 .leaf .leaf) (.splitX 460691737 (.splitY 997215677 .leaf (.splitX 419622563 .leaf .leaf)) (.splitY 997215677 .leaf .leaf)))) (.splitY 990362711 (.splitX 624968433 .leaf .leaf) (.splitY 994931355 (.splitX 624968433 .leaf .leaf) (.splitX 624968433 (.splitY 997215677 .leaf (.splitX 583899259 .leaf .leaf)) (.splitY 997215677 .leaf (.splitX 666037607 .leaf .leaf)))))))))

private theorem certChunk29_ok : certChunk29.check 378553390 707106781 853303391 999500000 = true := by
  decide

private def certChunk30 : BoxTree :=
  (.splitY 478553390 .skip (.splitY 592830085 .skip (.splitY 649968433 .skip (.splitY 678537607 .skip (.splitY 692822194 .skip (.splitY 699964487 .skip (.splitY 703535634 .skip (.splitY 705321207 .skip (.splitY 706213994 .skip (.splitY 706660387 .skip .leaf))))))))))

private theorem certChunk30_ok : certChunk30.check 707106781 707106782 250000000 707106781 = true := by
  decide

private def certChunk31 : BoxTree :=
  .leaf

private theorem certChunk31_ok : certChunk31.check 707106781 707106782 707106781 707106782 = true := by
  decide

private def certChunk32 : BoxTree :=
  (.splitY 725381358 (.splitY 716244070 (.splitY 711675426 (.splitY 709391104 (.splitY 708248943 (.splitY 707677862 .leaf .leaf) (.splitY 708820023 .leaf .leaf)) (.splitY 710533265 (.splitY 709962184 .leaf .leaf) (.splitY 711104345 .leaf .leaf))) (.splitY 713959748 (.splitY 712817587 (.splitY 712246506 .leaf .leaf) (.splitY 713388667 .leaf .leaf)) (.splitY 715101909 (.splitY 714530828 .leaf .leaf) (.splitY 715672989 .leaf .leaf)))) (.splitY 720812714 (.splitY 718528392 (.splitY 717386231 (.splitY 716815150 .leaf .leaf) .leaf) (.splitY 719670553 .leaf .leaf)) (.splitY 723097036 (.splitY 721954875 .leaf .leaf) (.splitY 724239197 .leaf .leaf)))) (.splitY 734518646 (.splitY 729950002 (.splitY 727665680 (.splitY 726523519 .leaf .leaf) (.splitY 728807841 .leaf .leaf)) (.splitY 732234324 (.splitY 731092163 .leaf .leaf) (.splitY 733376485 .leaf .leaf))) (.splitY 739087290 (.splitY 736802968 (.splitY 735660807 .leaf .leaf) (.splitY 737945129 .leaf .leaf)) (.splitY 741371612 (.splitY 740229451 .leaf .leaf) (.splitY 742513773 .leaf .leaf)))))

private theorem certChunk32_ok : certChunk32.check 707106781 707106782 707106782 743655934 = true := by
  decide

private def certChunk33 : BoxTree :=
  (.splitY 761930510 (.splitY 752793222 (.splitY 748224578 (.splitY 745940256 (.splitY 744798095 .leaf .leaf) (.splitY 747082417 .leaf .leaf)) (.splitY 750508900 .leaf .leaf)) (.splitY 757361866 (.splitY 755077544 .leaf .leaf) (.splitY 759646188 .leaf .leaf))) (.splitY 771067798 (.splitY 766499154 (.splitY 764214832 .leaf .leaf) (.splitY 768783476 .leaf .leaf)) (.splitY 775636442 (.splitY 773352120 .leaf .leaf) (.splitY 777920764 .leaf .leaf))))

private theorem certChunk33_ok : certChunk33.check 707106781 707106782 743655934 780205086 = true := by
  decide

private def certChunk34 : BoxTree :=
  (.splitY 816754238 (.splitY 798479662 (.splitY 789342374 (.splitY 784773730 (.splitY 782489408 .leaf .leaf) (.splitY 787058052 .leaf .leaf)) (.splitY 793911018 (.splitY 791626696 .leaf .leaf) .leaf)) (.splitY 807616950 (.splitY 803048306 .leaf .leaf) (.splitY 812185594 .leaf .leaf))) (.splitY 835028814 (.splitY 825891526 (.splitY 821322882 .leaf .leaf) (.splitY 830460170 .leaf .leaf)) (.splitY 844166102 (.splitY 839597458 .leaf .leaf) (.splitY 848734746 .leaf .leaf))))

private theorem certChunk34_ok : certChunk34.check 707106781 707106782 780205086 853303391 = true := by
  decide

private def certChunk35 : BoxTree :=
  (.splitY 926401695 (.splitY 889852543 (.splitY 871577967 (.splitY 862440679 (.splitY 857872035 .leaf .leaf) .leaf) (.splitY 880715255 .leaf .leaf)) (.splitY 908127119 (.splitY 898989831 .leaf .leaf) (.splitY 917264407 .leaf .leaf))) (.splitY 962950847 (.splitY 944676271 (.splitY 935538983 .leaf .leaf) (.splitY 953813559 .leaf .leaf)) (.splitY 981225423 (.splitY 972088135 .leaf .leaf) (.splitY 990362711 .leaf (.splitY 994931355 .leaf (.splitY 997215677 .leaf .leaf))))))

private theorem certChunk35_ok : certChunk35.check 707106781 707106782 853303391 999500000 = true := by
  decide

private def certChunk36 : BoxTree :=
  .skip

private theorem certChunk36_ok : certChunk36.check 707106782 985000000 250000000 707106781 = true := by
  decide

private def certChunk37 : BoxTree :=
  (.splitX 846053391 (.splitX 776580086 (.splitX 741843434 (.splitX 724475108 (.splitX 715790945 (.splitX 711448863 (.splitX 709277822 (.splitX 708192302 (.splitX 707649542 .leaf .skip) .skip) .skip) .skip) .skip) .skip) .skip) .skip) .skip)

private theorem certChunk37_ok : certChunk37.check 707106782 985000000 707106781 707106782 = true := by
  decide

private def certChunk38 : BoxTree :=
  (.splitX 846053391 (.splitY 780205086 (.splitX 776580086 (.splitY 743655934 (.splitX 741843434 (.splitY 725381358 (.splitX 724475108 (.splitY 716244070 (.splitX 715790945 .leaf .leaf) (.splitX 715790945 .leaf .leaf)) (.splitX 733159271 (.splitY 716244070 .skip .leaf) .skip)) (.splitX 724475108 (.splitY 734518646 (.splitX 715790945 .leaf .leaf) .leaf) (.splitY 734518646 .leaf .leaf))) (.splitX 759211760 (.splitY 725381358 .skip (.splitX 750527597 .leaf .skip)) .skip)) (.splitX 741843434 (.splitY 761930510 (.splitX 724475108 (.splitY 752793222 .leaf .leaf) (.splitY 752793222 .leaf .leaf)) (.splitX 724475108 .leaf .leaf)) (.splitY 761930510 (.splitX 759211760 .leaf .leaf) (.splitX 759211760 .leaf .leaf)))) (.splitX 811316738 (.splitY 743655934 .skip (.splitX 793948412 (.splitY 761930510 .skip .leaf) .skip)) .skip)) (.splitX 776580086 (.splitY 816754238 (.splitX 741843434 (.splitY 798479662 (.splitX 724475108 .leaf .leaf) (.splitX 724475108 .leaf .leaf)) (.splitY 798479662 (.splitX 759211760 .leaf .leaf) (.splitX 759211760 .leaf .leaf))) (.splitX 741843434 (.splitY 835028814 .leaf .leaf) (.splitY 835028814 .leaf .leaf))) (.splitY 816754238 (.splitX 811316738 (.splitY 798479662 (.splitX 793948412 .leaf .leaf) (.splitX 793948412 .leaf .leaf)) (.splitX 828685064 (.splitY 798479662 .skip .leaf) .skip)) (.splitX 811316738 (.splitY 835028814 .leaf .leaf) (.splitY 835028814 .leaf .leaf))))) (.splitX 915526695 (.splitY 780205086 .skip (.splitX 880790043 (.splitY 816754238 .skip (.splitX 863421717 .leaf .skip)) .skip)) .skip))

private theorem certChunk38_ok : certChunk38.check 707106782 985000000 707106782 853303391 = true := by
  decide

private def certChunk39 : BoxTree :=
  (.splitX 846053391 (.splitX 776580086 (.splitY 889852543 (.splitX 741843434 (.splitY 871577967 .leaf .leaf) (.splitY 871577967 .leaf .leaf)) (.splitX 741843434 .leaf (.splitY 908127119 .leaf .leaf))) (.splitY 889852543 (.splitX 811316738 (.splitY 871577967 .leaf .leaf) (.splitY 871577967 .leaf .leaf)) (.splitX 811316738 (.splitY 908127119 .leaf .leaf) (.splitY 908127119 .leaf .leaf)))) (.splitX 915526695 (.splitY 889852543 (.splitX 880790043 (.splitY 871577967 .leaf .leaf) (.splitX 898158369 .leaf .skip)) (.splitX 880790043 (.splitY 908127119 .leaf .leaf) (.splitY 908127119 .leaf .leaf))) (.splitX 950263347 (.splitY 889852543 .skip (.splitX 932895021 .leaf .skip)) .skip)))

private theorem certChunk39_ok : certChunk39.check 707106782 985000000 853303391 926401695 = true := by
  decide

private def certChunk40 : BoxTree :=
  (.splitY 962950847 (.splitX 776580086 (.splitX 741843434 .leaf .leaf) (.splitX 811316738 (.splitY 944676271 .leaf .leaf) (.splitY 944676271 .leaf .leaf))) (.splitY 981225423 (.splitX 776580086 .leaf (.splitX 811316738 .leaf .leaf)) (.splitY 990362711 (.splitX 776580086 .leaf .leaf) (.splitX 776580086 (.splitY 994931355 .leaf (.splitY 997215677 .leaf (.splitY 998357838 .leaf (.splitX 741843434 .leaf .leaf)))) (.splitY 994931355 .leaf (.splitY 997215677 .leaf (.splitX 811316738 .leaf .leaf)))))))

private theorem certChunk40_ok : certChunk40.check 707106782 846053391 926401695 999500000 = true := by
  decide

private def certChunk41 : BoxTree :=
  (.splitX 915526695 (.splitX 880790043 (.splitY 944676271 .leaf .leaf) (.splitY 944676271 .leaf .leaf)) (.splitX 950263347 (.splitY 944676271 .leaf (.splitX 932895021 .leaf .leaf)) (.splitX 967631673 (.splitY 944676271 .skip .leaf) .skip)))

private theorem certChunk41_ok : certChunk41.check 846053391 985000000 926401695 962950847 = true := by
  decide

private def certChunk42 : BoxTree :=
  (.splitY 981225423 (.splitX 915526695 (.splitX 880790043 .leaf .leaf) (.splitX 950263347 (.splitX 932895021 .leaf .leaf) (.splitX 967631673 .leaf (.splitX 976315836 .leaf .leaf)))) (.splitX 915526695 (.splitY 990362711 (.splitX 880790043 .leaf .leaf) (.splitY 994931355 (.splitX 880790043 .leaf .leaf) (.splitX 880790043 (.splitY 997215677 .leaf (.splitY 998357838 .leaf .leaf)) (.splitY 997215677 .leaf (.splitY 998357838 .leaf .leaf))))) (.splitY 990362711 (.splitX 950263347 (.splitX 932895021 .leaf .leaf) (.splitX 967631673 .leaf (.splitX 976315836 .leaf .leaf))) (.splitX 950263347 (.splitY 994931355 .leaf (.splitY 997215677 .leaf (.splitX 932895021 .leaf (.splitY 998357838 .leaf .leaf)))) (.splitY 994931355 (.splitX 967631673 .leaf (.splitX 976315836 .leaf .leaf)) (.splitX 967631673 (.splitY 997215677 .leaf (.splitY 998357838 .leaf .leaf)) (.splitY 997215677 (.splitX 976315836 .leaf .leaf) (.splitX 976315836 (.splitY 998357838 .leaf .leaf) (.splitY 998357838 .leaf .leaf)))))))))

private theorem certChunk42_ok : certChunk42.check 846053391 985000000 962950847 999500000 = true := by
  decide

/-- **Interior Certificate Theorem**: `0 ≤ M_gap x y` for ALL `(x, y)` in
`[50_000_000 / S, 985_000_000 / S] × [250_000_000 / S, 999_500_000 / S]` with `x ≤ y`,
verified purely by Lean's kernel (`decide`, zero `native_decide`). -/
theorem M_gap_interior {x y : ℝ}
    (hx0 : (50000000 : ℝ) / SR ≤ x) (hx1 : x ≤ (985000000 : ℝ) / SR)
    (hy0 : (250000000 : ℝ) / SR ≤ y) (hy1 : y ≤ (999500000 : ℝ) / SR)
    (hxy : x ≤ y) : 0 ≤ M_gap x y := by
  by_cases hx_707106781 : x ≤ (707106781 : ℝ) / SR
  ·
    by_cases hy_707106781 : y ≤ (707106781 : ℝ) / SR
    ·
      by_cases hx_378553390 : x ≤ (378553390 : ℝ) / SR
      ·
        exact certChunk0.check_sound 50000000 378553390 250000000 707106781 certChunk0_ok hx0 hx_378553390 hy0 hy_707106781 hxy
      · have hx_378553390' : (378553390 : ℝ) / SR ≤ x := le_of_not_ge hx_378553390
        by_cases hy_478553390 : y ≤ (478553390 : ℝ) / SR
        ·
          exact certChunk1.check_sound 378553390 707106781 250000000 478553390 certChunk1_ok hx_378553390' hx_707106781 hy0 hy_478553390 hxy
        · have hy_478553390' : (478553390 : ℝ) / SR ≤ y := le_of_not_ge hy_478553390
          by_cases hx_542830085 : x ≤ (542830085 : ℝ) / SR
          ·
            exact certChunk2.check_sound 378553390 542830085 478553390 707106781 certChunk2_ok hx_378553390' hx_542830085 hy_478553390' hy_707106781 hxy
          · have hx_542830085' : (542830085 : ℝ) / SR ≤ x := le_of_not_ge hx_542830085
            by_cases hy_592830085 : y ≤ (592830085 : ℝ) / SR
            ·
              exact certChunk3.check_sound 542830085 707106781 478553390 592830085 certChunk3_ok hx_542830085' hx_707106781 hy_478553390' hy_592830085 hxy
            · have hy_592830085' : (592830085 : ℝ) / SR ≤ y := le_of_not_ge hy_592830085
              by_cases hx_624968433 : x ≤ (624968433 : ℝ) / SR
              ·
                exact certChunk4.check_sound 542830085 624968433 592830085 707106781 certChunk4_ok hx_542830085' hx_624968433 hy_592830085' hy_707106781 hxy
              · have hx_624968433' : (624968433 : ℝ) / SR ≤ x := le_of_not_ge hx_624968433
                by_cases hy_649968433 : y ≤ (649968433 : ℝ) / SR
                ·
                  exact certChunk5.check_sound 624968433 707106781 592830085 649968433 certChunk5_ok hx_624968433' hx_707106781 hy_592830085' hy_649968433 hxy
                · have hy_649968433' : (649968433 : ℝ) / SR ≤ y := le_of_not_ge hy_649968433
                  by_cases hx_666037607 : x ≤ (666037607 : ℝ) / SR
                  ·
                    by_cases hy_678537607 : y ≤ (678537607 : ℝ) / SR
                    ·
                      exact certChunk6.check_sound 624968433 666037607 649968433 678537607 certChunk6_ok hx_624968433' hx_666037607 hy_649968433' hy_678537607 hxy
                    · have hy_678537607' : (678537607 : ℝ) / SR ≤ y := le_of_not_ge hy_678537607
                      exact certChunk7.check_sound 624968433 666037607 678537607 707106781 certChunk7_ok hx_624968433' hx_666037607 hy_678537607' hy_707106781 hxy
                  · have hx_666037607' : (666037607 : ℝ) / SR ≤ x := le_of_not_ge hx_666037607
                    by_cases hy_678537607 : y ≤ (678537607 : ℝ) / SR
                    ·
                      exact certChunk8.check_sound 666037607 707106781 649968433 678537607 certChunk8_ok hx_666037607' hx_707106781 hy_649968433' hy_678537607 hxy
                    · have hy_678537607' : (678537607 : ℝ) / SR ≤ y := le_of_not_ge hy_678537607
                      by_cases hx_686572194 : x ≤ (686572194 : ℝ) / SR
                      ·
                        by_cases hy_692822194 : y ≤ (692822194 : ℝ) / SR
                        ·
                          by_cases hx_676304900 : x ≤ (676304900 : ℝ) / SR
                          ·
                            exact certChunk9.check_sound 666037607 676304900 678537607 692822194 certChunk9_ok hx_666037607' hx_676304900 hy_678537607' hy_692822194 hxy
                          · have hx_676304900' : (676304900 : ℝ) / SR ≤ x := le_of_not_ge hx_676304900
                            exact certChunk10.check_sound 676304900 686572194 678537607 692822194 certChunk10_ok hx_676304900' hx_686572194 hy_678537607' hy_692822194 hxy
                        · have hy_692822194' : (692822194 : ℝ) / SR ≤ y := le_of_not_ge hy_692822194
                          exact certChunk11.check_sound 666037607 686572194 692822194 707106781 certChunk11_ok hx_666037607' hx_686572194 hy_692822194' hy_707106781 hxy
                      · have hx_686572194' : (686572194 : ℝ) / SR ≤ x := le_of_not_ge hx_686572194
                        exact certChunk12.check_sound 686572194 707106781 678537607 707106781 certChunk12_ok hx_686572194' hx_707106781 hy_678537607' hy_707106781 hxy
    · have hy_707106781' : (707106781 : ℝ) / SR ≤ y := le_of_not_ge hy_707106781
      by_cases hy_707106782 : y ≤ (707106782 : ℝ) / SR
      ·
        by_cases hx_378553390 : x ≤ (378553390 : ℝ) / SR
        ·
          exact certChunk13.check_sound 50000000 378553390 707106781 707106782 certChunk13_ok hx0 hx_378553390 hy_707106781' hy_707106782 hxy
        · have hx_378553390' : (378553390 : ℝ) / SR ≤ x := le_of_not_ge hx_378553390
          by_cases hx_542830085 : x ≤ (542830085 : ℝ) / SR
          ·
            exact certChunk14.check_sound 378553390 542830085 707106781 707106782 certChunk14_ok hx_378553390' hx_542830085 hy_707106781' hy_707106782 hxy
          · have hx_542830085' : (542830085 : ℝ) / SR ≤ x := le_of_not_ge hx_542830085
            by_cases hx_624968433 : x ≤ (624968433 : ℝ) / SR
            ·
              exact certChunk15.check_sound 542830085 624968433 707106781 707106782 certChunk15_ok hx_542830085' hx_624968433 hy_707106781' hy_707106782 hxy
            · have hx_624968433' : (624968433 : ℝ) / SR ≤ x := le_of_not_ge hx_624968433
              by_cases hx_666037607 : x ≤ (666037607 : ℝ) / SR
              ·
                exact certChunk16.check_sound 624968433 666037607 707106781 707106782 certChunk16_ok hx_624968433' hx_666037607 hy_707106781' hy_707106782 hxy
              · have hx_666037607' : (666037607 : ℝ) / SR ≤ x := le_of_not_ge hx_666037607
                by_cases hx_686572194 : x ≤ (686572194 : ℝ) / SR
                ·
                  by_cases hx_676304900 : x ≤ (676304900 : ℝ) / SR
                  ·
                    exact certChunk17.check_sound 666037607 676304900 707106781 707106782 certChunk17_ok hx_666037607' hx_676304900 hy_707106781' hy_707106782 hxy
                  · have hx_676304900' : (676304900 : ℝ) / SR ≤ x := le_of_not_ge hx_676304900
                    exact certChunk18.check_sound 676304900 686572194 707106781 707106782 certChunk18_ok hx_676304900' hx_686572194 hy_707106781' hy_707106782 hxy
                · have hx_686572194' : (686572194 : ℝ) / SR ≤ x := le_of_not_ge hx_686572194
                  by_cases hx_696839487 : x ≤ (696839487 : ℝ) / SR
                  ·
                    exact certChunk19.check_sound 686572194 696839487 707106781 707106782 certChunk19_ok hx_686572194' hx_696839487 hy_707106781' hy_707106782 hxy
                  · have hx_696839487' : (696839487 : ℝ) / SR ≤ x := le_of_not_ge hx_696839487
                    exact certChunk20.check_sound 696839487 707106781 707106781 707106782 certChunk20_ok hx_696839487' hx_707106781 hy_707106781' hy_707106782 hxy
      · have hy_707106782' : (707106782 : ℝ) / SR ≤ y := le_of_not_ge hy_707106782
        by_cases hy_853303391 : y ≤ (853303391 : ℝ) / SR
        ·
          by_cases hx_378553390 : x ≤ (378553390 : ℝ) / SR
          ·
            exact certChunk21.check_sound 50000000 378553390 707106782 853303391 certChunk21_ok hx0 hx_378553390 hy_707106782' hy_853303391 hxy
          · have hx_378553390' : (378553390 : ℝ) / SR ≤ x := le_of_not_ge hx_378553390
            by_cases hx_542830085 : x ≤ (542830085 : ℝ) / SR
            ·
              exact certChunk22.check_sound 378553390 542830085 707106782 853303391 certChunk22_ok hx_378553390' hx_542830085 hy_707106782' hy_853303391 hxy
            · have hx_542830085' : (542830085 : ℝ) / SR ≤ x := le_of_not_ge hx_542830085
              by_cases hy_780205086 : y ≤ (780205086 : ℝ) / SR
              ·
                by_cases hx_624968433 : x ≤ (624968433 : ℝ) / SR
                ·
                  exact certChunk23.check_sound 542830085 624968433 707106782 780205086 certChunk23_ok hx_542830085' hx_624968433 hy_707106782' hy_780205086 hxy
                · have hx_624968433' : (624968433 : ℝ) / SR ≤ x := le_of_not_ge hx_624968433
                  exact certChunk24.check_sound 624968433 707106781 707106782 780205086 certChunk24_ok hx_624968433' hx_707106781 hy_707106782' hy_780205086 hxy
              · have hy_780205086' : (780205086 : ℝ) / SR ≤ y := le_of_not_ge hy_780205086
                exact certChunk25.check_sound 542830085 707106781 780205086 853303391 certChunk25_ok hx_542830085' hx_707106781 hy_780205086' hy_853303391 hxy
        · have hy_853303391' : (853303391 : ℝ) / SR ≤ y := le_of_not_ge hy_853303391
          by_cases hx_378553390 : x ≤ (378553390 : ℝ) / SR
          ·
            by_cases hy_926401695 : y ≤ (926401695 : ℝ) / SR
            ·
              exact certChunk26.check_sound 50000000 378553390 853303391 926401695 certChunk26_ok hx0 hx_378553390 hy_853303391' hy_926401695 hxy
            · have hy_926401695' : (926401695 : ℝ) / SR ≤ y := le_of_not_ge hy_926401695
              by_cases hx_214276695 : x ≤ (214276695 : ℝ) / SR
              ·
                exact certChunk27.check_sound 50000000 214276695 926401695 999500000 certChunk27_ok hx0 hx_214276695 hy_926401695' hy1 hxy
              · have hx_214276695' : (214276695 : ℝ) / SR ≤ x := le_of_not_ge hx_214276695
                exact certChunk28.check_sound 214276695 378553390 926401695 999500000 certChunk28_ok hx_214276695' hx_378553390 hy_926401695' hy1 hxy
          · have hx_378553390' : (378553390 : ℝ) / SR ≤ x := le_of_not_ge hx_378553390
            exact certChunk29.check_sound 378553390 707106781 853303391 999500000 certChunk29_ok hx_378553390' hx_707106781 hy_853303391' hy1 hxy
  · have hx_707106781' : (707106781 : ℝ) / SR ≤ x := le_of_not_ge hx_707106781
    by_cases hx_707106782 : x ≤ (707106782 : ℝ) / SR
    ·
      by_cases hy_707106781 : y ≤ (707106781 : ℝ) / SR
      ·
        exact certChunk30.check_sound 707106781 707106782 250000000 707106781 certChunk30_ok hx_707106781' hx_707106782 hy0 hy_707106781 hxy
      · have hy_707106781' : (707106781 : ℝ) / SR ≤ y := le_of_not_ge hy_707106781
        by_cases hy_707106782 : y ≤ (707106782 : ℝ) / SR
        ·
          exact certChunk31.check_sound 707106781 707106782 707106781 707106782 certChunk31_ok hx_707106781' hx_707106782 hy_707106781' hy_707106782 hxy
        · have hy_707106782' : (707106782 : ℝ) / SR ≤ y := le_of_not_ge hy_707106782
          by_cases hy_853303391 : y ≤ (853303391 : ℝ) / SR
          ·
            by_cases hy_780205086 : y ≤ (780205086 : ℝ) / SR
            ·
              by_cases hy_743655934 : y ≤ (743655934 : ℝ) / SR
              ·
                exact certChunk32.check_sound 707106781 707106782 707106782 743655934 certChunk32_ok hx_707106781' hx_707106782 hy_707106782' hy_743655934 hxy
              · have hy_743655934' : (743655934 : ℝ) / SR ≤ y := le_of_not_ge hy_743655934
                exact certChunk33.check_sound 707106781 707106782 743655934 780205086 certChunk33_ok hx_707106781' hx_707106782 hy_743655934' hy_780205086 hxy
            · have hy_780205086' : (780205086 : ℝ) / SR ≤ y := le_of_not_ge hy_780205086
              exact certChunk34.check_sound 707106781 707106782 780205086 853303391 certChunk34_ok hx_707106781' hx_707106782 hy_780205086' hy_853303391 hxy
          · have hy_853303391' : (853303391 : ℝ) / SR ≤ y := le_of_not_ge hy_853303391
            exact certChunk35.check_sound 707106781 707106782 853303391 999500000 certChunk35_ok hx_707106781' hx_707106782 hy_853303391' hy1 hxy
    · have hx_707106782' : (707106782 : ℝ) / SR ≤ x := le_of_not_ge hx_707106782
      by_cases hy_707106781 : y ≤ (707106781 : ℝ) / SR
      ·
        exact certChunk36.check_sound 707106782 985000000 250000000 707106781 certChunk36_ok hx_707106782' hx1 hy0 hy_707106781 hxy
      · have hy_707106781' : (707106781 : ℝ) / SR ≤ y := le_of_not_ge hy_707106781
        by_cases hy_707106782 : y ≤ (707106782 : ℝ) / SR
        ·
          exact certChunk37.check_sound 707106782 985000000 707106781 707106782 certChunk37_ok hx_707106782' hx1 hy_707106781' hy_707106782 hxy
        · have hy_707106782' : (707106782 : ℝ) / SR ≤ y := le_of_not_ge hy_707106782
          by_cases hy_853303391 : y ≤ (853303391 : ℝ) / SR
          ·
            exact certChunk38.check_sound 707106782 985000000 707106782 853303391 certChunk38_ok hx_707106782' hx1 hy_707106782' hy_853303391 hxy
          · have hy_853303391' : (853303391 : ℝ) / SR ≤ y := le_of_not_ge hy_853303391
            by_cases hy_926401695 : y ≤ (926401695 : ℝ) / SR
            ·
              exact certChunk39.check_sound 707106782 985000000 853303391 926401695 certChunk39_ok hx_707106782' hx1 hy_853303391' hy_926401695 hxy
            · have hy_926401695' : (926401695 : ℝ) / SR ≤ y := le_of_not_ge hy_926401695
              by_cases hx_846053391 : x ≤ (846053391 : ℝ) / SR
              ·
                exact certChunk40.check_sound 707106782 846053391 926401695 999500000 certChunk40_ok hx_707106782' hx_846053391 hy_926401695' hy1 hxy
              · have hx_846053391' : (846053391 : ℝ) / SR ≤ x := le_of_not_ge hx_846053391
                by_cases hy_962950847 : y ≤ (962950847 : ℝ) / SR
                ·
                  exact certChunk41.check_sound 846053391 985000000 926401695 962950847 certChunk41_ok hx_846053391' hx1 hy_926401695' hy_962950847 hxy
                · have hy_962950847' : (962950847 : ℝ) / SR ≤ y := le_of_not_ge hy_962950847
                  exact certChunk42.check_sound 846053391 985000000 962950847 999500000 certChunk42_ok hx_846053391' hx1 hy_962950847' hy1 hxy

end UnionClosed.Interval
