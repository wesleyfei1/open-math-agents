import ResidueHead

/-! Kernel-checkable running states for the finite head product. -/

namespace Erdos1052Residue

set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option linter.style.longLine false

private theorem absent29_0 :
    run .absent29 (1000000000000000, 0) (List.range' 11 512) =
      (1013308462342106, 1014361795260914) := by decide +kernel

private theorem absent29_1 :
    run .absent29 (1013308462342106, 1014361795260914) (List.range' 523 512) =
      (1013361564350947, 1014414952469228) := by decide +kernel

private theorem absent29_2 :
    run .absent29 (1013361564350947, 1014414952469228) (List.range' 1035 512) =
      (1013380214782280, 1014433622287660) := by decide +kernel

private theorem absent29_3 :
    run .absent29 (1013380214782280, 1014433622287660) (List.range' 1547 453) =
      (1013388465381369, 1014441881463237) := by decide +kernel

theorem absent29_states : headStates .absent29 = (1013388465381369, 1014441881463237) := by
  change run .absent29 (1000000000000000, 0) (List.range' 11 1989) = (1013388465381369, 1014441881463237)
  exact (run_range_trans .absent29 (run_range_trans .absent29 absent29_0 absent29_1) (run_range_trans .absent29 absent29_2 absent29_3))

private theorem absent41_0 :
    run .absent41 (1000000000000000, 0) (List.range' 11 512) =
      (1013909113885530, 1014963071180896) := by decide +kernel

private theorem absent41_1 :
    run .absent41 (1013909113885530, 1014963071180896) (List.range' 523 512) =
      (1013962247371268, 1015016259898830) := by decide +kernel

private theorem absent41_2 :
    run .absent41 (1013962247371268, 1015016259898830) (List.range' 1035 512) =
      (1013980908857881, 1015034940784034) := by decide +kernel

private theorem absent41_3 :
    run .absent41 (1013980908857881, 1015034940784034) (List.range' 1547 453) =
      (1013989164347615, 1015043204855343) := by decide +kernel

theorem absent41_states : headStates .absent41 = (1013989164347615, 1015043204855343) := by
  change run .absent41 (1000000000000000, 0) (List.range' 11 1989) = (1013989164347615, 1015043204855343)
  exact (run_range_trans .absent41 (run_range_trans .absent41 absent41_0 absent41_1) (run_range_trans .absent41 absent41_2 absent41_3))

private theorem saturated_0 :
    run .saturated (1000000000000000, 0) (List.range' 11 512) =
      (1014468159658149, 1015522698080916) := by decide +kernel

private theorem saturated_1 :
    run .saturated (1014468159658149, 1015522698080916) (List.range' 523 512) =
      (1014518623794755, 1015573214674934) := by decide +kernel

private theorem saturated_2 :
    run .saturated (1014518623794755, 1015573214674934) (List.range' 1035 512) =
      (1014536655468104, 1015591265092186) := by decide +kernel

private theorem saturated_3 :
    run .saturated (1014536655468104, 1015591265092186) (List.range' 1547 512) =
      (1014544610554203, 1015599228447586) := by decide +kernel

private theorem saturated_4 :
    run .saturated (1014544610554203, 1015599228447586) (List.range' 2059 512) =
      (1014549579204014, 1015604202262303) := by decide +kernel

private theorem saturated_5 :
    run .saturated (1014549579204014, 1015604202262303) (List.range' 2571 512) =
      (1014552892371417, 1015607518873738) := by decide +kernel

private theorem saturated_6 :
    run .saturated (1014552892371417, 1015607518873738) (List.range' 3083 512) =
      (1014555615713077, 1015610245046311) := by decide +kernel

private theorem saturated_7 :
    run .saturated (1014555615713077, 1015610245046311) (List.range' 3595 512) =
      (1014557182609088, 1015611813571108) := by decide +kernel

private theorem saturated_8 :
    run .saturated (1014557182609088, 1015611813571108) (List.range' 4107 512) =
      (1014558158966508, 1015612790943451) := by decide +kernel

private theorem saturated_9 :
    run .saturated (1014558158966508, 1015612790943451) (List.range' 4619 512) =
      (1014559229764690, 1015613862854727) := by decide +kernel

private theorem saturated_10 :
    run .saturated (1014559229764690, 1015613862854727) (List.range' 5131 512) =
      (1014559952628556, 1015614586470008) := by decide +kernel

private theorem saturated_11 :
    run .saturated (1014559952628556, 1015614586470008) (List.range' 5643 512) =
      (1014560601134136, 1015615235649708) := by decide +kernel

private theorem saturated_12 :
    run .saturated (1014560601134136, 1015615235649708) (List.range' 6155 512) =
      (1014561171340163, 1015615806448461) := by decide +kernel

private theorem saturated_13 :
    run .saturated (1014561171340163, 1015615806448461) (List.range' 6667 512) =
      (1014561683592933, 1015616319233718) := by decide +kernel

private theorem saturated_14 :
    run .saturated (1014561683592933, 1015616319233718) (List.range' 7179 512) =
      (1014562085899628, 1015616721958610) := by decide +kernel

private theorem saturated_15 :
    run .saturated (1014562085899628, 1015616721958610) (List.range' 7691 512) =
      (1014562389396033, 1015617025770498) := by decide +kernel

private theorem saturated_16 :
    run .saturated (1014562389396033, 1015617025770498) (List.range' 8203 512) =
      (1014562657218166, 1015617293871033) := by decide +kernel

private theorem saturated_17 :
    run .saturated (1014562657218166, 1015617293871033) (List.range' 8715 512) =
      (1014562947519472, 1015617584474108) := by decide +kernel

private theorem saturated_18 :
    run .saturated (1014562947519472, 1015617584474108) (List.range' 9227 512) =
      (1014563229174136, 1015617866421552) := by decide +kernel

private theorem saturated_19 :
    run .saturated (1014563229174136, 1015617866421552) (List.range' 9739 512) =
      (1014563514036192, 1015618151579725) := by decide +kernel

private theorem saturated_20 :
    run .saturated (1014563514036192, 1015618151579725) (List.range' 10251 512) =
      (1014563688834954, 1015618326560191) := by decide +kernel

private theorem saturated_21 :
    run .saturated (1014563688834954, 1015618326560191) (List.range' 10763 512) =
      (1014563839946082, 1015618477828404) := by decide +kernel

private theorem saturated_22 :
    run .saturated (1014563839946082, 1015618477828404) (List.range' 11275 512) =
      (1014563977767936, 1015618615793524) := by decide +kernel

private theorem saturated_23 :
    run .saturated (1014563977767936, 1015618615793524) (List.range' 11787 512) =
      (1014564145862847, 1015618784063168) := by decide +kernel

private theorem saturated_24 :
    run .saturated (1014564145862847, 1015618784063168) (List.range' 12299 512) =
      (1014564293430448, 1015618931784164) := by decide +kernel

private theorem saturated_25 :
    run .saturated (1014564293430448, 1015618931784164) (List.range' 12811 512) =
      (1014564401038763, 1015619039504338) := by decide +kernel

private theorem saturated_26 :
    run .saturated (1014564401038763, 1015619039504338) (List.range' 13323 512) =
      (1014564510286550, 1015619148865689) := by decide +kernel

private theorem saturated_27 :
    run .saturated (1014564510286550, 1015619148865689) (List.range' 13835 512) =
      (1014564582090199, 1015619220743978) := by decide +kernel

private theorem saturated_28 :
    run .saturated (1014564582090199, 1015619220743978) (List.range' 14347 512) =
      (1014564687091259, 1015619325854185) := by decide +kernel

private theorem saturated_29 :
    run .saturated (1014564687091259, 1015619325854185) (List.range' 14859 512) =
      (1014564780263854, 1015619419123629) := by decide +kernel

private theorem saturated_30 :
    run .saturated (1014564780263854, 1015619419123629) (List.range' 15371 512) =
      (1014564871758545, 1015619510713432) := by decide +kernel

private theorem saturated_31 :
    run .saturated (1014564871758545, 1015619510713432) (List.range' 15883 512) =
      (1014564941869682, 1015619580897451) := by decide +kernel

private theorem saturated_32 :
    run .saturated (1014564941869682, 1015619580897451) (List.range' 16395 512) =
      (1014565014800528, 1015619653904107) := by decide +kernel

private theorem saturated_33 :
    run .saturated (1014565014800528, 1015619653904107) (List.range' 16907 512) =
      (1014565066393441, 1015619705550656) := by decide +kernel

private theorem saturated_34 :
    run .saturated (1014565066393441, 1015619705550656) (List.range' 17419 512) =
      (1014565147770435, 1015619787012242) := by decide +kernel

private theorem saturated_35 :
    run .saturated (1014565147770435, 1015619787012242) (List.range' 17931 512) =
      (1014565221424438, 1015619860742808) := by decide +kernel

private theorem saturated_36 :
    run .saturated (1014565221424438, 1015619860742808) (List.range' 18443 512) =
      (1014565273549300, 1015619912921852) := by decide +kernel

private theorem saturated_37 :
    run .saturated (1014565273549300, 1015619912921852) (List.range' 18955 512) =
      (1014565331212448, 1015619970644938) := by decide +kernel

private theorem saturated_38 :
    run .saturated (1014565331212448, 1015619970644938) (List.range' 19467 512) =
      (1014565378073937, 1015620017555142) := by decide +kernel

private theorem saturated_39 :
    run .saturated (1014565378073937, 1015620017555142) (List.range' 19979 512) =
      (1014565422936490, 1015620062464329) := by decide +kernel

private theorem saturated_40 :
    run .saturated (1014565422936490, 1015620062464329) (List.range' 20491 512) =
      (1014565469965016, 1015620109541738) := by decide +kernel

private theorem saturated_41 :
    run .saturated (1014565469965016, 1015620109541738) (List.range' 21003 512) =
      (1014565510599541, 1015620150218502) := by decide +kernel

private theorem saturated_42 :
    run .saturated (1014565510599541, 1015620150218502) (List.range' 21515 512) =
      (1014565553498650, 1015620193162202) := by decide +kernel

private theorem saturated_43 :
    run .saturated (1014565553498650, 1015620193162202) (List.range' 22027 512) =
      (1014565598593414, 1015620238303840) := by decide +kernel

private theorem saturated_44 :
    run .saturated (1014565598593414, 1015620238303840) (List.range' 22539 512) =
      (1014565645574367, 1015620285333630) := by decide +kernel

private theorem saturated_45 :
    run .saturated (1014565645574367, 1015620285333630) (List.range' 23051 512) =
      (1014565681178788, 1015620320975060) := by decide +kernel

private theorem saturated_46 :
    run .saturated (1014565681178788, 1015620320975060) (List.range' 23563 512) =
      (1014565718768635, 1015620358603980) := by decide +kernel

private theorem saturated_47 :
    run .saturated (1014565718768635, 1015620358603980) (List.range' 24075 512) =
      (1014565756509010, 1015620396383590) := by decide +kernel

private theorem saturated_48 :
    run .saturated (1014565756509010, 1015620396383590) (List.range' 24587 512) =
      (1014565779563432, 1015620419461980) := by decide +kernel

private theorem saturated_49 :
    run .saturated (1014565779563432, 1015620419461980) (List.range' 25099 512) =
      (1014565809518653, 1015620449448339) := by decide +kernel

private theorem saturated_50 :
    run .saturated (1014565809518653, 1015620449448339) (List.range' 25611 512) =
      (1014565839816701, 1015620479777880) := by decide +kernel

private theorem saturated_51 :
    run .saturated (1014565839816701, 1015620479777880) (List.range' 26123 512) =
      (1014565866082574, 1015620506071057) := by decide +kernel

private theorem saturated_52 :
    run .saturated (1014565866082574, 1015620506071057) (List.range' 26635 512) =
      (1014565895610276, 1015620535629456) := by decide +kernel

private theorem saturated_53 :
    run .saturated (1014565895610276, 1015620535629456) (List.range' 27147 512) =
      (1014565919972528, 1015620560017030) := by decide +kernel

private theorem saturated_54 :
    run .saturated (1014565919972528, 1015620560017030) (List.range' 27659 512) =
      (1014565946035356, 1015620586106952) := by decide +kernel

private theorem saturated_55 :
    run .saturated (1014565946035356, 1015620586106952) (List.range' 28171 512) =
      (1014565971145531, 1015620611243229) := by decide +kernel

private theorem saturated_56 :
    run .saturated (1014565971145531, 1015620611243229) (List.range' 28683 512) =
      (1014565994177744, 1015620634299382) := by decide +kernel

private theorem saturated_57 :
    run .saturated (1014565994177744, 1015620634299382) (List.range' 29195 512) =
      (1014566015271373, 1015620655414941) := by decide +kernel

private theorem saturated_58 :
    run .saturated (1014566015271373, 1015620655414941) (List.range' 29707 512) =
      (1014566036725852, 1015620676891720) := by decide +kernel

private theorem saturated_59 :
    run .saturated (1014566036725852, 1015620676891720) (List.range' 30219 512) =
      (1014566053110370, 1015620693293272) := by decide +kernel

private theorem saturated_60 :
    run .saturated (1014566053110370, 1015620693293272) (List.range' 30731 512) =
      (1014566076322611, 1015620716529642) := by decide +kernel

private theorem saturated_61 :
    run .saturated (1014566076322611, 1015620716529642) (List.range' 31243 512) =
      (1014566091699204, 1015620731922218) := by decide +kernel

private theorem saturated_62 :
    run .saturated (1014566091699204, 1015620731922218) (List.range' 31755 512) =
      (1014566109517515, 1015620749759054) := by decide +kernel

private theorem saturated_63 :
    run .saturated (1014566109517515, 1015620749759054) (List.range' 32267 512) =
      (1014566126823856, 1015620767083385) := by decide +kernel

private theorem saturated_64 :
    run .saturated (1014566126823856, 1015620767083385) (List.range' 32779 512) =
      (1014566147291363, 1015620787572167) := by decide +kernel

private theorem saturated_65 :
    run .saturated (1014566147291363, 1015620787572167) (List.range' 33291 309) =
      (1014566159072784, 1015620799365836) := by decide +kernel

theorem saturated_states : headStates .saturated = (1014566159072784, 1015620799365836) := by
  change run .saturated (1000000000000000, 0) (List.range' 11 33589) = (1014566159072784, 1015620799365836)
  exact (run_range_trans .saturated (run_range_trans .saturated (run_range_trans .saturated (run_range_trans .saturated (run_range_trans .saturated (run_range_trans .saturated saturated_0 saturated_1) (run_range_trans .saturated saturated_2 saturated_3)) (run_range_trans .saturated (run_range_trans .saturated saturated_4 saturated_5) (run_range_trans .saturated saturated_6 saturated_7))) (run_range_trans .saturated (run_range_trans .saturated (run_range_trans .saturated saturated_8 saturated_9) (run_range_trans .saturated saturated_10 saturated_11)) (run_range_trans .saturated (run_range_trans .saturated saturated_12 saturated_13) (run_range_trans .saturated saturated_14 saturated_15)))) (run_range_trans .saturated (run_range_trans .saturated (run_range_trans .saturated (run_range_trans .saturated saturated_16 saturated_17) (run_range_trans .saturated saturated_18 saturated_19)) (run_range_trans .saturated (run_range_trans .saturated saturated_20 saturated_21) (run_range_trans .saturated saturated_22 saturated_23))) (run_range_trans .saturated (run_range_trans .saturated (run_range_trans .saturated saturated_24 saturated_25) (run_range_trans .saturated saturated_26 saturated_27)) (run_range_trans .saturated (run_range_trans .saturated saturated_28 saturated_29) (run_range_trans .saturated saturated_30 (run_range_trans .saturated saturated_31 saturated_32)))))) (run_range_trans .saturated (run_range_trans .saturated (run_range_trans .saturated (run_range_trans .saturated (run_range_trans .saturated saturated_33 saturated_34) (run_range_trans .saturated saturated_35 saturated_36)) (run_range_trans .saturated (run_range_trans .saturated saturated_37 saturated_38) (run_range_trans .saturated saturated_39 saturated_40))) (run_range_trans .saturated (run_range_trans .saturated (run_range_trans .saturated saturated_41 saturated_42) (run_range_trans .saturated saturated_43 saturated_44)) (run_range_trans .saturated (run_range_trans .saturated saturated_45 saturated_46) (run_range_trans .saturated saturated_47 saturated_48)))) (run_range_trans .saturated (run_range_trans .saturated (run_range_trans .saturated (run_range_trans .saturated saturated_49 saturated_50) (run_range_trans .saturated saturated_51 saturated_52)) (run_range_trans .saturated (run_range_trans .saturated saturated_53 saturated_54) (run_range_trans .saturated saturated_55 saturated_56))) (run_range_trans .saturated (run_range_trans .saturated (run_range_trans .saturated saturated_57 saturated_58) (run_range_trans .saturated saturated_59 saturated_60)) (run_range_trans .saturated (run_range_trans .saturated saturated_61 saturated_62) (run_range_trans .saturated saturated_63 (run_range_trans .saturated saturated_64 saturated_65)))))))

theorem head_computation (s : Scenario) :
    headCap s < productLimit s * (1-tailDeficit s) := by
  cases s
  · simp only [headCap, absent29_states]
    norm_num [normalized, scale, productLimit, tailDeficit]
  · simp only [headCap, absent41_states]
    norm_num [normalized, scale, productLimit, tailDeficit]
  · simp only [headCap, saturated_states]
    norm_num [normalized, scale, productLimit, tailDeficit]

#print axioms head_computation

end Erdos1052Residue
