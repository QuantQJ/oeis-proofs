"""Independently re-establish all six previously listed records with the same verifier."""
import ast
import os
from pathlib import Path
import subprocess

known=[(1,1),(2,3),(8,15),(128,255),(5888,11985),(2037248,4158795),(387383296,791597265)]
for (start,old),(stop,minimum) in zip(known,known[1:]):
    env=dict(os.environ,RECORD_LOW=str(start),RECORD_HIGH=str(stop),RECORD_B=f'{old}/{start}',PREFIX_FROM='1',PREFIX_TO=str(stop.bit_length()-1))
    r=subprocess.run(['gp','-s','384M','-fq','verify_record.gp'],cwd=Path(__file__).resolve().parent,
                     env=env,check=True,text=True,capture_output=True)
    result=ast.literal_eval(r.stdout.strip().splitlines()[-1][7:])
    if result[-1]!=[[stop,minimum]]:raise ValueError(result)
    print(f'{stop} {minimum} {result[2]}',flush=True)
