#!/bin/bash
# usage: run.sh NGPU   (logs to /root/run.log; markers SETUP_OK / ALL_DONE)
set -x
NGPU=$1; cd /root; export DEBIAN_FRONTEND=noninteractive
nvidia-smi --query-gpu=index,name,driver_version,clocks.max.sm,power.limit,pcie.link.gen.current --format=csv
for i in 1 2 3; do apt-get update -qq && apt-get install -y -qq git python3-pip >/dev/null && break; sleep 5; done
git clone -q https://github.com/fireblocks-labs/pqb.git && cd pqb && git checkout -q e99da3d2ed5d7e248bfdadb6f935ca837214572d || { echo SETUP_FAIL; exit 1; }
git rev-parse HEAD; git status --porcelain | wc -l
pip3 install -q coincurve==21.0.0 || { echo SETUP_FAIL; exit 1; }
cd grinder
CMD=$(PYTHONPATH=/root/pqb/pqb/src python3 -c "from pqb import grinderbin as g; print(g.nvcc_command('nvidia/cuda:12.6.3-devel-ubuntu22.04'))")
echo "BUILD: $CMD"; nvcc --version | tail -2
t0=$(date +%s); eval "$CMD" || { echo SETUP_FAIL; exit 1; }; echo "build_s $(( $(date +%s) - t0 ))"
sha256sum grind grind.cu common.cuh ptx_field.cuh
echo "prebuilt_gz_sha $(sha256sum bin/*.gz)"; echo "prebuilt_bin_sha $(gunzip -c bin/*.gz | sha256sum)"
echo SETUP_OK
python3 -I /root/driver.py /root/pqb /root/pqb/grinder/grind /root/out $NGPU 45 3 400
echo DRIVER_EXIT $?
cd /root/pqb/pqb && CUDA_VISIBLE_DEVICES=0 PYTHONPATH=/root/pqb/pqb/src PQB_HOME=$(mktemp -d) PQB_GPU_GRINDER=/root/pqb/grinder/grind PQB_GPU_CANDIDATE=/root/pqb/grinder timeout 900 python3 -m unittest tests.test_gpu -v > /root/test_gpu.log 2>&1; echo TEST_GPU_EXIT $?
echo ALL_DONE
