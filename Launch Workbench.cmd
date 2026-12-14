@echo off
setlocal
cd /d "%~dp0"

set "WORKBENCH_NODE="
for %%I in (node.exe) do set "WORKBENCH_NODE=%%~$PATH:I"
if not defined WORKBENCH_NODE set "WORKBENCH_NODE=%TEMP%\algorithm-gui-runtime\node-v24.13.0-win-x64\node.exe"
if not exist "%WORKBENCH_NODE%" (
    echo Node.js was not found. Install Node.js 24, then double-click this file again.
    pause
    exit /b 1
)

if not exist "node_modules\vite\package.json" (
    echo Installing workbench dependencies...
    for %%I in ("%WORKBENCH_NODE%") do call "%%~dpInpm.cmd" ci
    if errorlevel 1 (
        pause
        exit /b 1
    )
)

"%WORKBENCH_NODE%" "%~dp0launch.mjs"
if errorlevel 1 pause
